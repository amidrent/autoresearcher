package intake

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/netip"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"
	"unicode/utf8"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/v6/verifier"
)

type roundTripFunc func(*http.Request) (*http.Response, error)

func (f roundTripFunc) RoundTrip(r *http.Request) (*http.Response, error) {
	return f(r)
}

func makeResponse(status int, contentType, body string, headers map[string]string) *http.Response {
	h := make(http.Header)
	if contentType != "" {
		h.Set("Content-Type", contentType)
	}
	for k, v := range headers {
		h.Set(k, v)
	}
	return &http.Response{
		StatusCode: status,
		Header:     h,
		Body:       io.NopCloser(strings.NewReader(body)),
	}
}

type mockExtractor struct {
	mu          sync.Mutex
	calls       int
	totalPages  int
	pagesBySHA  map[string][]RawPage
	totalBySHA  map[string]int
	defaultPage []RawPage
	err         error
}

func (m *mockExtractor) ExtractPages(_ context.Context, pdfBytes []byte, maxScanPages int) (int, []RawPage, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.calls++
	if m.err != nil {
		return 0, nil, m.err
	}
	h := sha256Hex(pdfBytes)
	pages := m.defaultPage
	if p, ok := m.pagesBySHA[h]; ok {
		pages = p
	}
	total := len(pages)
	if m.totalPages > total {
		total = m.totalPages
	}
	if t, ok := m.totalBySHA[h]; ok {
		total = t
	}
	if maxScanPages > 0 && len(pages) > maxScanPages {
		pages = pages[:maxScanPages]
	}
	return total, pages, nil
}

func writeTestCredsFile(t *testing.T, content string) string {
	t.Helper()
	p := filepath.Join(t.TempDir(), "creds.env")
	if err := os.WriteFile(p, []byte(content), 0600); err != nil {
		t.Fatal(err)
	}
	return p
}

func minimalValidPDF(text string) []byte {
	// Synthesize a valid single-page PDF 1.4 document with extractable text.
	stream := fmt.Sprintf("BT /F1 12 Tf 72 720 Td (%s) Tj ET\n", strings.NewReplacer("\\", "\\\\", "(", "\\(", ")", "\\)").Replace(text))
	var b bytes.Buffer
	b.WriteString("%PDF-1.4\n")
	offsets := make([]int, 0, 6)
	writeObj := func(obj string) {
		offsets = append(offsets, b.Len())
		b.WriteString(obj)
	}
	writeObj("1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n")
	writeObj("2 0 obj\n<< /Type /Pages /Kids [3 0 R] /Count 1 >>\nendobj\n")
	writeObj("3 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Contents 4 0 R /Resources << /Font << /F1 5 0 R >> >> >>\nendobj\n")
	writeObj(fmt.Sprintf("4 0 obj\n<< /Length %d >>\nstream\n%sendstream\nendobj\n", len(stream), stream))
	writeObj("5 0 obj\n<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>\nendobj\n")
	xrefStart := b.Len()
	fmt.Fprintf(&b, "xref\n0 %d\n0000000000 65535 f \n", len(offsets)+1)
	for _, off := range offsets {
		fmt.Fprintf(&b, "%010d 00000 n \n", off)
	}
	fmt.Fprintf(&b, "trailer\n<< /Size %d /Root 1 0 R >>\nstartxref\n%d\n%%%%EOF\n", len(offsets)+1, xrefStart)
	return b.Bytes()
}

func TestSSRFIPAndURLValidation(t *testing.T) {
	blockedIPs := []string{
		"127.0.0.1",
		"::1",
		"::ffff:127.0.0.1",
		"::ffff:169.254.169.254",
		"::ffff:10.0.0.1",
		"169.254.169.254",
		"10.0.0.5",
		"172.16.0.1",
		"192.168.1.1",
		"0.0.0.1",
		"100.64.0.1",
		"192.0.0.1",
		"192.0.2.1",
		"198.18.0.1",
		"198.51.100.1",
		"203.0.113.1",
		"240.0.0.1",
		"64:ff9b::a9fe:a9fe",
		"64:ff9b:1::1",
		"100::1",
		"2001:db8::1",
		"fc00::1",
		"fe80::1",
	}
	for _, raw := range blockedIPs {
		addr := netip.MustParseAddr(raw)
		if AllowedPublicIP(addr) {
			t.Fatalf("expected SSRF IP %s to be blocked", raw)
		}
	}

	allowedIPs := []string{
		"128.84.21.199",
		"1.1.1.1",
		"2606:2800:220:1:248:1893:25c8:1946",
	}
	for _, raw := range allowedIPs {
		addr := netip.MustParseAddr(raw)
		if !AllowedPublicIP(addr) {
			t.Fatalf("expected public IP %s to be allowed", raw)
		}
	}

	// Verify URL validation: non-https, non-443, userinfo, unallowlisted host.
	userinfoURL := "https://alice" + "@arxiv.org/pdf/2401.12345.pdf"
	badURLs := []string{
		"http://arxiv.org/pdf/2401.12345.pdf",
		"https://arxiv.org:8443/pdf/2401.12345.pdf",
		userinfoURL,
		"https://evil.example.org/paper.pdf",
		"https://arxiv.org/pdf/2401.12345.pdf\n",
	}
	for _, u := range badURLs {
		if _, err := ValidateRemoteURL(u, AllowedPDFHosts); err == nil {
			t.Fatalf("expected URL %q to be rejected", u)
		}
	}
	if _, err := ValidateRemoteURL("https://arxiv.org/pdf/2401.12345.pdf", AllowedPDFHosts); err != nil {
		t.Fatalf("expected valid arXiv URL to pass, got %v", err)
	}
	if _, err := ValidateRemoteURL("https://arxiv.org:443/pdf/2401.12345.pdf", AllowedPDFHosts); err != nil {
		t.Fatalf("expected explicit :443 arXiv URL to pass, got %v", err)
	}

	// Verify transport disables ambient proxies and dials validated IP literal directly.
	var dialedAddr string
	sentinelErr := errors.New("dial-hook-reached")
	tr := newSafeHTTPTransport(
		AllowedPDFHosts,
		func(_ context.Context, _, host string) ([]netip.Addr, error) {
			if host != "arxiv.org" {
				t.Fatalf("unexpected lookup host %q", host)
			}
			return []netip.Addr{
				netip.MustParseAddr("::ffff:127.0.0.1"),
				netip.MustParseAddr("64:ff9b::a9fe:a9fe"),
				netip.MustParseAddr("128.84.21.199"),
			}, nil
		},
		func(_ context.Context, _, addr string) (net.Conn, error) {
			dialedAddr = addr
			return nil, sentinelErr
		},
	)
	if tr.Proxy != nil {
		t.Fatal("expected Proxy to be nil to disable ambient HTTP proxies")
	}
	_, err := tr.DialContext(context.Background(), "tcp", "arxiv.org:443")
	if !errors.Is(err, sentinelErr) {
		t.Fatalf("expected dial hook sentinel error, got %v", err)
	}
	if dialedAddr != "128.84.21.199:443" {
		t.Fatalf("expected direct validated IP dial 128.84.21.199:443, got %q", dialedAddr)
	}

	// Verify all-private DNS resolution fails closed without dialing.
	dialCalled := false
	trBlocked := newSafeHTTPTransport(
		AllowedPDFHosts,
		func(_ context.Context, _, _ string) ([]netip.Addr, error) {
			return []netip.Addr{
				netip.MustParseAddr("::ffff:169.254.169.254"),
				netip.MustParseAddr("64:ff9b::a9fe:a9fe"),
			}, nil
		},
		func(_ context.Context, _, _ string) (net.Conn, error) {
			dialCalled = true
			return nil, nil
		},
	)
	if _, err := trBlocked.DialContext(context.Background(), "tcp", "arxiv.org:443"); err == nil {
		t.Fatal("expected blocked IP dial to fail")
	}
	if dialCalled {
		t.Fatal("dial function must not be called when all resolved IPs are blocked")
	}
}

func TestRemotePDFFailureCasesAndSecretRedaction(t *testing.T) {
	const oaSecret = "fixture-openalex-secret-987654"
	credsFile := writeTestCredsFile(t, "OPENALEX_API_KEY="+oaSecret+"\n")
	creds, err := novelty.LoadRegistryCredentials(credsFile)
	if err != nil {
		t.Fatalf("LoadRegistryCredentials: %v", err)
	}

	// 1. Redirect to unallowlisted host is rejected cleanly.
	trRedirect := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		return makeResponse(http.StatusFound, "text/plain", "", map[string]string{
			"Location": "https://unallowlisted.example.org/evil.pdf",
		}), nil
	})
	if _, _, err := DownloadRemotePDF(context.Background(), trRedirect, "https://arxiv.org/pdf/2401.12345.pdf", creds); err == nil {
		t.Fatal("expected redirect to unallowlisted host to fail")
	}

	// 2. Non-PDF magic is rejected cleanly.
	trHTML := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		return makeResponse(http.StatusOK, "text/html", "<html>not a pdf</html>", nil), nil
	})
	if _, _, err := DownloadRemotePDF(context.Background(), trHTML, "https://arxiv.org/pdf/2401.12345.pdf", creds); err == nil || !strings.Contains(err.Error(), "%PDF-") {
		t.Fatalf("expected non-PDF magic error, got %v", err)
	}

	// 3. Oversized (>32 MiB) remote PDF is rejected cleanly.
	trOversize := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		big := make([]byte, MaxRemotePDFBytes+64)
		copy(big, "%PDF-1.7\n")
		return &http.Response{
			StatusCode: http.StatusOK,
			Header:     http.Header{"Content-Type": []string{"application/pdf"}},
			Body:       io.NopCloser(bytes.NewReader(big)),
		}, nil
	})
	if _, _, err := DownloadRemotePDF(context.Background(), trOversize, "https://arxiv.org/pdf/2401.12345.pdf", creds); err == nil || !strings.Contains(err.Error(), "32 MiB") {
		t.Fatalf("expected 32 MiB limit error, got %v", err)
	}

	// 4. Secret echoed in transport error, Location header, or OpenAlex response body is scrubbed!
	trLeak := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		switch r.URL.Host {
		case "api.openalex.org":
			// Verify key was sent in query, then echo it in an error to test redaction!
			if r.URL.Query().Get("api_key") != oaSecret {
				t.Errorf("expected api_key in OpenAlex request, got %q", r.URL.Query().Get("api_key"))
			}
			return nil, fmt.Errorf("upstream failed for key %s (%s)", oaSecret, url.QueryEscape(oaSecret))
		case "export.arxiv.org":
			return makeResponse(http.StatusOK, "application/atom+xml", `<?xml version="1.0"?><feed></feed>`, nil), nil
		case "api.crossref.org":
			return makeResponse(http.StatusOK, "application/json", `{"message":{"items":[]}}`, nil), nil
		case "www.mathnet.ru":
			return makeResponse(http.StatusOK, "text/html", `<html><body>no results</body></html>`, nil), nil
		case "optimization-online.org":
			return makeResponse(http.StatusOK, "text/html", `<html><body></body></html>`, nil), nil
		case "api2.openreview.net":
			return makeResponse(http.StatusOK, "application/json", `{"notes":[]}`, nil), nil
		case "api.archives-ouvertes.fr":
			return makeResponse(http.StatusOK, "application/json", `{"response":{"docs":[]}}`, nil), nil
		case "api.zbmath.org":
			return makeResponse(http.StatusNotFound, "application/json", `{"status":{"status_code":404,"internal_code":"successful access. No results found."},"result":null}`, nil), nil
		default:
			return makeResponse(http.StatusNotFound, "text/plain", "", nil), nil
		}
	})
	_, _, regErrs := DiscoverCandidates(context.Background(), []string{"adaptive robust control"}, trLeak, creds)
	foundOA := false
	for _, re := range regErrs {
		if re.Registry == "openalex" {
			foundOA = true
			if strings.Contains(re.Error, oaSecret) || strings.Contains(re.Error, url.QueryEscape(oaSecret)) {
				t.Fatalf("secret leaked into registry error: %q", re.Error)
			}
			if re.Error != "<redacted-secret>" {
				t.Fatalf("expected <redacted-secret>, got %q", re.Error)
			}
		}
	}
	if !foundOA {
		t.Fatal("expected openalex registry error to be recorded")
	}

	// Also test Location header secret scrubbing on remote PDF fetch.
	trLocSecret := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		return makeResponse(http.StatusFound, "text/plain", "", map[string]string{
			"Location": "https://arxiv.org/pdf/2401.12345.pdf?leak=" + oaSecret,
		}), nil
	})
	_, _, err = DownloadRemotePDF(context.Background(), trLocSecret, "https://arxiv.org/pdf/2401.12345.pdf", creds)
	if err == nil || strings.Contains(err.Error(), oaSecret) {
		t.Fatalf("expected redacted redirect error, got %v", err)
	}
}

func TestLocalPDFValidationSymlinkFIFOAndPairing(t *testing.T) {
	dir := t.TempDir()
	goodPDF := filepath.Join(dir, "advisor_secret_draft_name.pdf")
	if err := os.WriteFile(goodPDF, minimalValidPDF("Theorem 1.1: Stability bound."), 0600); err != nil {
		t.Fatal(err)
	}

	// 1. Symlink rejected without leaking host path.
	symPDF := filepath.Join(dir, "secret_symlink_name.pdf")
	if err := os.Symlink(goodPDF, symPDF); err != nil {
		t.Fatal(err)
	}
	if _, _, err := ReadLocalPDF(symPDF, 1); !errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrInput for symlink, got %v", err)
	} else if strings.Contains(err.Error(), "secret_symlink_name") || strings.Contains(err.Error(), dir) {
		t.Fatalf("host path leaked in symlink error: %v", err)
	}

	// 2. FIFO rejected immediately without hanging (O_NONBLOCK + !IsRegular).
	fifoPDF := filepath.Join(dir, "secret_fifo_name.pdf")
	if err := syscall.Mkfifo(fifoPDF, 0600); err != nil {
		t.Fatal(err)
	}
	done := make(chan error, 1)
	go func() {
		_, _, err := ReadLocalPDF(fifoPDF, 1)
		done <- err
	}()
	select {
	case err := <-done:
		if !errors.Is(err, ErrInput) {
			t.Fatalf("expected ErrInput for FIFO, got %v", err)
		}
		if strings.Contains(err.Error(), "secret_fifo_name") || strings.Contains(err.Error(), dir) {
			t.Fatalf("host path leaked in FIFO error: %v", err)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("ReadLocalPDF hung on FIFO instead of failing immediately with O_NONBLOCK")
	}

	// 3. Hard-linked PDF (Nlink == 2) rejected.
	hardPDF := filepath.Join(dir, "hardlink.pdf")
	if err := os.Link(goodPDF, hardPDF); err != nil {
		t.Fatal(err)
	}
	if _, _, err := ReadLocalPDF(hardPDF, 1); !errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrInput for hard-linked PDF, got %v", err)
	}
	_ = os.Remove(hardPDF)

	// 4. Non-PDF magic rejected.
	badMagic := filepath.Join(dir, "not_a_pdf.pdf")
	if err := os.WriteFile(badMagic, []byte("plain text not pdf"), 0600); err != nil {
		t.Fatal(err)
	}
	if _, _, err := ReadLocalPDF(badMagic, 1); !errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrInput for bad magic, got %v", err)
	}

	// 5. Local ID grammar validation (including legacy arXiv math/0601001).
	for _, validID := range []string{
		"arxiv:2401.12345",
		"arxiv:2401.12345v2",
		"arxiv:math/0601001",
		"doi:10.1137/21m1432100",
		"mathnet:izv1234",
		"mathnet:izv/1234",
	} {
		if _, err := ValidateLocalID(validID); err != nil {
			t.Fatalf("expected valid local-id %q, got %v", validID, err)
		}
	}
	for _, invalidID := range []string{
		"",
		"local:abcdef123456",
		"arxiv:2401.12345\nfoo",
		"arxiv:2401.12345 bar",
		"doi:10.1234/foo.",
		"doi:10.1234/foo,bar",
		"doi:10.1234/../etc",
		"http://arxiv.org/abs/2401.12345",
	} {
		if _, err := ValidateLocalID(invalidID); !errors.Is(err, ErrInput) {
			t.Fatalf("expected ErrInput for invalid local-id %q, got %v", invalidID, err)
		}
	}

	// 6. Pairing mismatch & duplicate local IDs fail closed.
	optsBadPair := Options{
		Topic:          "test topic",
		RunDir:         t.TempDir(),
		LocalPDFs:      []string{goodPDF, goodPDF},
		LocalIDs:       []string{"arxiv:2401.12345"},
		MaxPDFs:        5,
		MaxPagesPerPDF: 6,
	}
	if err := optsBadPair.Validate(); !errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrInput for pairing mismatch, got %v", err)
	}
	optsDupID := Options{
		Topic:          "test topic",
		RunDir:         t.TempDir(),
		LocalPDFs:      []string{goodPDF, goodPDF},
		LocalIDs:       []string{"arxiv:2401.12345", "ARXIV:2401.12345"},
		MaxPDFs:        5,
		MaxPagesPerPDF: 6,
	}
	if err := optsDupID.Validate(); !errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrInput for duplicate local-id, got %v", err)
	}

	// 7. Duplicate local SHA-256 fails closed at Run time (exit 2).
	copyPDF := filepath.Join(dir, "copy_same_bytes.pdf")
	rawGood, err := os.ReadFile(goodPDF)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(copyPDF, rawGood, 0600); err != nil {
		t.Fatal(err)
	}
	_, err = Run(context.Background(), Options{
		Topic:            "convex duality",
		RunDir:           t.TempDir(),
		LocalPDFs:        []string{goodPDF, copyPDF},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        &mockExtractor{defaultPage: []RawPage{{PhysicalPage: 1, Text: "Theorem 1"}}},
	})
	if !errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrInput for duplicate local SHA-256, got %v", err)
	}
}

func TestPopplerExtractorBwrapArgvCapTruncationAndRealSmoke(t *testing.T) {
	pdfBytes := minimalValidPDF("Theorem 2.1: Adaptive robust transfer.")
	var capturedArgvs [][]string
	var observedMode os.FileMode
	var observedDirMode os.FileMode

	ext := &PopplerExtractor{
		MaxOutputBytes: 1024,
		Run: func(_ context.Context, dir string, argv []string) (ToolOutput, error) {
			capturedArgvs = append(capturedArgvs, slices.Clone(argv))
			if dst, err := os.Stat(dir); err == nil {
				observedDirMode = dst.Mode().Perm()
			}
			if fst, err := os.Stat(filepath.Join(dir, "input.pdf")); err == nil {
				observedMode = fst.Mode().Perm()
			}
			cmd := argv[len(argv)-2]
			if cmd == "pdfinfo" {
				return ToolOutput{Stdout: []byte("Title: Demo\nPages:          250\n"), ExitCode: 0}, nil
			}
			// pdftotext -f <p> -l <p> -nopgbrk /work/input.pdf -
			return ToolOutput{Stdout: []byte("Theorem 1: extracted page text"), ExitCode: 0}, nil
		},
	}

	total, pages, err := ext.ExtractPages(context.Background(), pdfBytes, MaxScanPages)
	if err != nil {
		t.Fatalf("ExtractPages: %v", err)
	}
	if total != 250 {
		t.Fatalf("expected total=250, got %d", total)
	}
	if len(pages) != MaxScanPages {
		t.Fatalf("expected scan capped at %d pages, got %d", MaxScanPages, len(pages))
	}
	if observedDirMode != 0700 {
		t.Fatalf("expected private temp dir mode 0700, got %o", observedDirMode)
	}
	if observedMode != 0600 {
		t.Fatalf("expected anonymous input.pdf mode 0600, got %o", observedMode)
	}
	if len(capturedArgvs) != 1+MaxScanPages {
		t.Fatalf("expected %d sandbox calls, got %d", 1+MaxScanPages, len(capturedArgvs))
	}
	firstArgv := capturedArgvs[0]
	for _, required := range []string{
		"bwrap", "--unshare-net", "--unshare-pid", "--unshare-ipc",
		"--unshare-uts", "--new-session", "--die-with-parent",
		"--tmpfs", "--ro-bind", "/usr", "--clearenv", "/work/input.pdf",
	} {
		if !slices.Contains(firstArgv, required) {
			t.Fatalf("bwrap argv missing %q: %v", required, firstArgv)
		}
	}

	// Verify oversized stdout cap rejection.
	extOversize := &PopplerExtractor{
		MaxOutputBytes: 64,
		Run: func(_ context.Context, _ string, _ []string) (ToolOutput, error) {
			return ToolOutput{Stdout: bytes.Repeat([]byte("A"), 128), ExitCode: 0}, nil
		},
	}
	if _, _, err := extOversize.ExtractPages(context.Background(), pdfBytes, 5); err == nil || !strings.Contains(err.Error(), "byte cap") {
		t.Fatalf("expected byte cap error, got %v", err)
	}

	// Verify direct toolBuffer cap rejects writes > limit.
	var tb toolBuffer
	tb.limit = 16
	if _, err := tb.Write([]byte("12345678901234567")); err == nil {
		t.Fatal("expected toolBuffer to reject write exceeding cap")
	}

	// Verify zero host-path leakage on Poppler failure.
	extFail := &PopplerExtractor{
		Run: func(_ context.Context, dir string, _ []string) (ToolOutput, error) {
			return ToolOutput{Stderr: []byte("error opening " + dir + "/input.pdf"), ExitCode: 1}, nil
		},
	}
	if _, _, err := extFail.ExtractPages(context.Background(), pdfBytes, 5); err == nil {
		t.Fatal("expected Poppler failure")
	} else if strings.Contains(err.Error(), "ar-intake-pdf-") {
		t.Fatalf("temp dir path leaked in Poppler error: %v", err)
	}

	// Real end-to-end bwrap + pdfinfo + pdftotext smoke test when binaries exist.
	if _, err1 := exec.LookPath("bwrap"); err1 == nil {
		if _, err2 := exec.LookPath("pdfinfo"); err2 == nil {
			if _, err3 := exec.LookPath("pdftotext"); err3 == nil {
				realExt := &PopplerExtractor{}
				rtotal, rpages, rerr := realExt.ExtractPages(context.Background(), pdfBytes, 5)
				if rerr != nil {
					t.Fatalf("real bwrap Poppler extraction failed: %v", rerr)
				}
				if rtotal != 1 || len(rpages) != 1 || !strings.Contains(rpages[0].Text, "Theorem 2.1") {
					t.Fatalf("unexpected real Poppler output: total=%d pages=%+v", rtotal, rpages)
				}
			}
		}
	}
}

func TestEndToEndAllRegistriesParserRoundTripAndHostileExcerpts(t *testing.T) {
	const privateTopicSentinel = "CONFIDENTIAL_ADVISOR_TOPIC_XYZ99"
	const publicQuery = "adaptive robust control"

	arxivPDF := minimalValidPDF("Theorem 1.1: Public arXiv result.")
	mathnetPDF := minimalValidPDF("Theorem 4.1: Public Math-Net result.")
	localUnIDPDF := minimalValidPDF("Теорема 2.1: Локальный результат.")
	localOverridePDF := minimalValidPDF("Lemma 3.2: Local override for DOI.")

	dir := t.TempDir()
	localUnIDPath := filepath.Join(dir, "private_notes_super_secret_filename.pdf")
	localOverridePath := filepath.Join(dir, "advisor_doi_copy_secret_filename.pdf")
	if err := os.WriteFile(localUnIDPath, localUnIDPDF, 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(localOverridePath, localOverridePDF, 0600); err != nil {
		t.Fatal(err)
	}

	var mu sync.Mutex
	seenHosts := map[string]int{}
	tr := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		mu.Lock()
		seenHosts[r.URL.Host]++
		mu.Unlock()
		// CRITICAL: --topic MUST NEVER leave the host in any outgoing URL!
		if strings.Contains(r.URL.String(), privateTopicSentinel) {
			t.Errorf("PRIVATE TOPIC LEAKED IN REMOTE URL: %s", r.URL.String())
		}
		switch r.URL.Host {
		case "export.arxiv.org":
			return makeResponse(http.StatusOK, "application/atom+xml", `<?xml version="1.0" encoding="UTF-8"?>
<feed xmlns="http://www.w3.org/2005/Atom">
  <entry>
    <id>http://arxiv.org/abs/2401.12345v1</id>
    <title>Adaptive Robust Control via Duality</title>
    <published>2024-01-15T00:00:00Z</published>
  </entry>
</feed>`, nil), nil
		case "api.openalex.org":
			return makeResponse(http.StatusOK, "application/json", `{
  "results": [
    {
      "id": "https://openalex.org/W1001",
      "doi": "https://doi.org/10.1137/24m000001",
      "title": "Duality in Discrete Optimal Control",
      "publication_year": 2024,
      "open_access": {"oa_url": "https://unallowlisted-publisher.example/paper.pdf"},
      "best_oa_location": {"pdf_url": "https://unallowlisted-publisher.example/paper.pdf", "landing_page_url": "https://doi.org/10.1137/24m000001"}
    }
  ]
}`, nil), nil
		case "api.crossref.org":
			return makeResponse(http.StatusOK, "application/json", `{
  "message": {
    "items": [
      {
        "DOI": "10.1137/24m000001",
        "title": ["Duality in Discrete Optimal Control"],
        "published": {"date-parts": [[2024]]}
      }
    ]
  }
}`, nil), nil
		case "www.mathnet.ru":
			if r.URL.Path == "/links/abc/izv4321.pdf" {
				return &http.Response{
					StatusCode: http.StatusOK,
					Header:     http.Header{"Content-Type": []string{"application/pdf"}},
					Body:       io.NopCloser(bytes.NewReader(mathnetPDF)),
				}, nil
			}
			return makeResponse(http.StatusOK, "text/html; charset=utf-8", `<html><body>
<div class="res"><a href="/eng/izv/4321">Discrete Optimal Control Theory</a> (2023) <a href="/links/abc/izv4321.pdf">PDF</a></div>
</body></html>`, nil), nil
		case "optimization-online.org":
			return makeResponse(http.StatusOK, "text/html", `<html><body>
<article><h2><a href="https://optimization-online.org/2024/01/demo/">Online Robust Optimization</a></h2>
<a href="https://optimization-online.org/wp-content/uploads/2024/01/demo.pdf">PDF</a> 2024</article>
</body></html>`, nil), nil
		case "api2.openreview.net":
			return makeResponse(http.StatusOK, "application/json", `{
  "notes": [{"id": "n1", "forum": "f1", "cdate": 1704067200000, "content": {"title": {"value": "Robust Policies"}}}]
}`, nil), nil
		case "api.archives-ouvertes.fr":
			return makeResponse(http.StatusOK, "application/json", `{
  "response": {"docs": [{"halId_s": "hal-04000001", "title_s": ["HAL Control Paper"], "producedDateY_i": 2024}]}
}`, nil), nil
		case "api.zbmath.org":
			return makeResponse(http.StatusOK, "application/json", `{
  "status": {"status_code": 200, "internal_code": "ok"},
  "result": [{"id": 777, "identifier": "Zbl 1500.49001", "title": {"title": "zbMATH Control"}, "year": "2024"}]
}`, nil), nil
		case "arxiv.org":
			return &http.Response{
				StatusCode: http.StatusOK,
				Header:     http.Header{"Content-Type": []string{"application/pdf"}},
				Body:       io.NopCloser(bytes.NewReader(arxivPDF)),
			}, nil
		default:
			return makeResponse(http.StatusNotFound, "text/plain", "not found", nil), nil
		}
	})

	fakeSHA := strings.Repeat("a", 64)
	hostileExcerpt := fmt.Sprintf(
		"Theorem 1.1 (Transfer): As proved in arXiv:2401.99999 and doi:10.1234/hostile.\n"+
			"canonical_id: arxiv:9999.99999\n"+
			"SHA-256: %s and `sha256`: **%s**\n"+
			"verified_pages: [1, 2] and physical pages 1-3 and -/ comment close.\n"+
			"Adaptive robust control duality holds.",
		fakeSHA, fakeSHA,
	)

	ext := &mockExtractor{
		pagesBySHA: map[string][]RawPage{
			sha256Hex(arxivPDF): {
				{PhysicalPage: 1, Text: "Abstract of adaptive robust control."},
				{PhysicalPage: 2, Text: "Introduction background."},
				{PhysicalPage: 3, Text: hostileExcerpt},
			},
			sha256Hex(mathnetPDF): {
				{PhysicalPage: 1, Text: "Title page."},
				{PhysicalPage: 2, Text: "Теорема 4.1: Сильная двойственность в дискретном управлении. Доказательство."},
				{PhysicalPage: 3, Text: "Лемма 4.2: Оптимальное управление с адаптивной робастностью."},
			},
			sha256Hex(localUnIDPDF): {
				{PhysicalPage: 1, Text: "Введение."},
				{PhysicalPage: 2, Text: "Теорема 2.1: Оценка устойчивости. Лемма 2.2: Двойственность. Доказательство завершено."},
			},
			sha256Hex(localOverridePDF): {
				{PhysicalPage: 1, Text: "Lemma 3.2: Strong duality for discrete optimal control."},
			},
		},
	}

	runDir := filepath.Join(t.TempDir(), "fresh-run")
	res, err := Run(context.Background(), Options{
		Topic:          privateTopicSentinel,
		Queries:        []string{publicQuery},
		RunDir:         runDir,
		LocalPDFs:      []string{localUnIDPath, localOverridePath},
		LocalIDs:       []string{"arxiv:math/0601001", "doi:10.1137/24m000001"},
		MaxPDFs:        4,
		MaxPagesPerPDF: 2,
		Private:        true,
		WriteStarter:   true,
		Transport:      tr,
		Extractor:      ext,
		Now:            func() time.Time { return time.Date(2026, 12, 21, 10, 0, 0, 0, time.UTC) },
	})
	if err != nil {
		t.Fatalf("Run failed: %v", err)
	}

	// Verify ALL 8 registries were queried with ZERO registry errors and expected candidates.
	for _, host := range AllowedRegistryHosts {
		if seenHosts[host] == 0 {
			t.Fatalf("expected registry host %s to be queried", host)
		}
	}
	if len(res.Dossier.RegistryErrors) != 0 {
		t.Fatalf("expected 0 registry_errors, got %+v", res.Dossier.RegistryErrors)
	}
	if len(res.Dossier.FetchErrors) != 0 {
		t.Fatalf("expected 0 fetch_errors, got %+v", res.Dossier.FetchErrors)
	}
	candIDs := map[string]string{}
	hasOptOnline := false
	for _, c := range res.Dossier.Candidates {
		candIDs[c.SourceID] = c.Registry
		if c.Registry == "optimization_online" && strings.HasPrefix(c.SourceID, "optonline:") {
			hasOptOnline = true
		}
	}
	for _, wantID := range []string{
		"arxiv:2401.12345v1",
		"doi:10.1137/24m000001",
		"mathnet:izv/4321",
		"openreview:f1",
		"hal:hal-04000001",
		"zbmath:Zbl 1500.49001",
	} {
		if _, ok := candIDs[wantID]; !ok {
			t.Fatalf("missing expected per-registry candidate ID %q in %+v", wantID, res.Dossier.Candidates)
		}
	}
	if !hasOptOnline {
		t.Fatalf("missing expected optimization_online candidate in %+v", res.Dossier.Candidates)
	}
	if !res.Dossier.PrivateSourcesUsed {
		t.Fatal("expected private_sources_used=true")
	}
	if !res.StarterWritten {
		t.Fatal("expected starter files written")
	}

	// Verify source_extracts.md round-trips cleanly through live paper.ParseSourceExtracts!
	extractsRaw, err := os.ReadFile(res.ExtractsPath)
	if err != nil {
		t.Fatal(err)
	}
	bindings, err := paper.ParseSourceExtracts(extractsRaw)
	if err != nil {
		t.Fatalf("paper.ParseSourceExtracts failed on rendered output: %v\n%s", err, string(extractsRaw))
	}
	if len(bindings) != 4 {
		t.Fatalf("expected 4 public bindings (arxiv:math/0601001, doi:10.1137/24m000001, arxiv:2401.12345v1, mathnet:izv/4321), got %d: %+v", len(bindings), bindings)
	}
	if b := bindings["arxiv:2401.12345v1"]; b.SourcePDFSHA256 != sha256Hex(arxivPDF) || !slices.Equal(b.VerifiedPages, []int{1, 3}) {
		t.Fatalf("arXiv binding mismatch: %+v", b)
	}
	if b := bindings["doi:10.1137/24m000001"]; b.SourcePDFSHA256 != sha256Hex(localOverridePDF) || !slices.Equal(b.VerifiedPages, []int{1}) {
		t.Fatalf("local override DOI binding mismatch: %+v", b)
	}
	if b := bindings["arxiv:math/0601001"]; b.SourcePDFSHA256 != sha256Hex(localUnIDPDF) || !slices.Equal(b.VerifiedPages, []int{1, 2}) {
		t.Fatalf("local arXiv binding mismatch: %+v", b)
	}
	mnBinding, ok := bindings["mathnet:izv/4321"]
	if !ok {
		t.Fatalf("missing real mathnet:izv/4321 binding in ParseSourceExtracts: %+v", bindings)
	}
	if mnBinding.SourcePDFSHA256 != sha256Hex(mathnetPDF) || !slices.Equal(mnBinding.VerifiedPages, []int{2, 3}) {
		t.Fatalf("mathnet binding mismatch: got %+v (want sha=%s pages=[2 3])", mnBinding, sha256Hex(mathnetPDF))
	}
	// Hostile excerpt IDs MUST NOT have been bound!
	if _, poisoned := bindings["arxiv:2401.99999"]; poisoned {
		t.Fatal("hostile excerpt arXiv ID poisoned ParseSourceExtracts")
	}
	if _, poisoned := bindings["doi:10.1234/hostile"]; poisoned {
		t.Fatal("hostile excerpt DOI poisoned ParseSourceExtracts")
	}

	// Verify zero local host-path / basename leakage in ALL generated files!
	for _, p := range []string{res.ExtractsPath, res.DossierPath, res.ProblemDraftPath, res.ChallengeDraftPath} {
		data, err := os.ReadFile(p)
		if err != nil {
			t.Fatal(err)
		}
		text := string(data)
		for _, forbidden := range []string{
			"private_notes_super_secret_filename",
			"advisor_doi_copy_secret_filename",
			dir,
		} {
			if strings.Contains(text, forbidden) {
				t.Fatalf("host path/filename %q leaked into %s", forbidden, p)
			}
		}
	}

	// Verify problem.draft.json decodes cleanly through novelty.Decode into admission.Problem!
	probRaw, err := os.ReadFile(res.ProblemDraftPath)
	if err != nil {
		t.Fatal(err)
	}
	var decodedProblem admission.Problem
	if err := novelty.Decode(probRaw, &decodedProblem); err != nil {
		t.Fatalf("novelty.Decode(problem.draft.json) failed: %v\n%s", err, string(probRaw))
	}
	if decodedProblem.SchemaVersion != admission.ProblemSchema || decodedProblem.ChallengeFile != admission.ChallengePath {
		t.Fatalf("unexpected decoded problem: %+v", decodedProblem)
	}

	// Verify Challenge.draft.lean passes verifier.ScanStaticForbidden (sorry == 0, 0 forbidden)!
	chalRaw, err := os.ReadFile(res.ChallengeDraftPath)
	if err != nil {
		t.Fatal(err)
	}
	sorryCount, forbidden := verifier.ScanStaticForbidden(string(chalRaw))
	if sorryCount != 0 || len(forbidden) != 0 {
		t.Fatalf("Challenge.draft.lean failed ScanStaticForbidden: sorry=%d forbidden=%v", sorryCount, forbidden)
	}
	if decodedProblem.ChallengeSHA256 != sha256Hex(chalRaw) {
		t.Fatalf("problem.draft.json ChallengeSHA256 mismatch")
	}
}

func TestMixedPublicAndUnIDLocalSourceInSourceExtracts(t *testing.T) {
	arxivPDF := minimalValidPDF("Theorem 1: Public theorem.")
	privatePDF := minimalValidPDF("Теорема 1: Приватная заметка.")

	dir := t.TempDir()
	privPath := filepath.Join(dir, "unid_private_secret.pdf")
	if err := os.WriteFile(privPath, privatePDF, 0600); err != nil {
		t.Fatal(err)
	}

	tr := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		switch r.URL.Host {
		case "export.arxiv.org":
			return makeResponse(http.StatusOK, "application/atom+xml", `<?xml version="1.0"?>
<feed xmlns="http://www.w3.org/2005/Atom">
  <entry><id>http://arxiv.org/abs/2402.54321</id><title>Mixed Public Source</title><published>2024-02-01</published></entry>
</feed>`, nil), nil
		case "arxiv.org":
			return &http.Response{StatusCode: 200, Header: http.Header{"Content-Type": []string{"application/pdf"}}, Body: io.NopCloser(bytes.NewReader(arxivPDF))}, nil
		case "api.zbmath.org":
			return makeResponse(http.StatusNotFound, "application/json", `{"status":{"status_code":404,"internal_code":"successful access. No results found."},"result":null}`, nil), nil
		default:
			return makeResponse(http.StatusOK, "application/json", `{"results":[],"message":{"items":[]},"notes":[],"response":{"docs":[]}}`, nil), nil
		}
	})

	ext := &mockExtractor{defaultPage: []RawPage{{PhysicalPage: 1, Text: "Theorem 1: Mixed test."}}}
	res, err := Run(context.Background(), Options{
		Topic:          "mixed public and private test",
		Queries:        []string{"convex optimization"},
		RunDir:         t.TempDir(),
		LocalPDFs:      []string{privPath},
		MaxPDFs:        5,
		MaxPagesPerPDF: 4,
		Private:        true,
		Transport:      tr,
		Extractor:      ext,
	})
	if err != nil {
		t.Fatalf("Run failed: %v", err)
	}
	raw, err := os.ReadFile(res.ExtractsPath)
	if err != nil {
		t.Fatal(err)
	}
	text := string(raw)
	localID := "local:" + sha256Hex(privatePDF)[:12]
	if !strings.Contains(text, "local_source_id: "+localID) {
		t.Fatalf("expected local_source_id: %s in extracts:\n%s", localID, text)
	}
	if strings.Contains(text, "canonical_id: local:") {
		t.Fatalf("un-ID'd local PDF must never emit canonical_id:\n%s", text)
	}
	bindings, err := paper.ParseSourceExtracts(raw)
	if err != nil {
		t.Fatalf("ParseSourceExtracts failed on mixed file: %v", err)
	}
	if len(bindings) != 1 || bindings["arxiv:2402.54321"].SourcePDFSHA256 != sha256Hex(arxivPDF) {
		t.Fatalf("expected exact single public binding arxiv:2402.54321, got %+v", bindings)
	}
}

func TestDNDBlockWritesDossierOnlyAndMakesZeroRemoteCalls(t *testing.T) {
	remoteCalled := false
	tr := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		remoteCalled = true
		return makeResponse(http.StatusOK, "text/plain", "", nil), nil
	})
	runDir := t.TempDir()
	res, err := Run(context.Background(), Options{
		Topic:          "WOWII conjecture 402 analysis",
		Queries:        []string{"graph theory"},
		RunDir:         runDir,
		MaxPDFs:        5,
		MaxPagesPerPDF: 6,
		Transport:      tr,
	})
	if !errors.Is(err, ErrDNDBlocked) || !errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrDNDBlocked (wrapping ErrInput), got %v", err)
	}
	if remoteCalled {
		t.Fatal("DND block must prevent ALL remote HTTP calls")
	}
	if len(res.Dossier.DNDHits) == 0 {
		t.Fatal("expected populated dnd_hits")
	}
	// Dossier must exist; source_extracts.md and drafts must NOT exist!
	dossierRaw, err := os.ReadFile(filepath.Join(runDir, dossierRelPath))
	if err != nil {
		t.Fatalf("expected intake_dossier.json on DND block: %v", err)
	}
	var parsed Dossier
	if err := json.Unmarshal(dossierRaw, &parsed); err != nil {
		t.Fatal(err)
	}
	if len(parsed.DNDHits) == 0 {
		t.Fatal("expected persisted dnd_hits in intake_dossier.json")
	}
	for _, absent := range []string{extractsRelPath, problemDraftRel, challengeDraftRel} {
		if _, err := os.Stat(filepath.Join(runDir, absent)); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("expected %s to NOT exist on DND block", absent)
		}
	}
}

func TestImmutabilityAndWriteStarterGuards(t *testing.T) {
	localPDF := filepath.Join(t.TempDir(), "ok.pdf")
	if err := os.WriteFile(localPDF, minimalValidPDF("Theorem 1"), 0600); err != nil {
		t.Fatal(err)
	}
	ext := &mockExtractor{defaultPage: []RawPage{{PhysicalPage: 1, Text: "Theorem 1"}}}

	// 1. Existing 01_intake/problem.json -> ErrImmutableRunDir (exit 2).
	runWithProblem := t.TempDir()
	if err := os.Mkdir(filepath.Join(runWithProblem, "01_intake"), 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(runWithProblem, problemStarterRel), []byte("{}"), 0600); err != nil {
		t.Fatal(err)
	}
	_, err := Run(context.Background(), Options{
		Topic:            "convex analysis",
		RunDir:           runWithProblem,
		LocalPDFs:        []string{localPDF},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        ext,
	})
	if !errors.Is(err, ErrImmutableRunDir) || !errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrImmutableRunDir for existing problem.json, got %v", err)
	}

	// 2. Existing 02_novelty/ -> ErrImmutableRunDir (exit 2).
	runWithNovelty := t.TempDir()
	if err := os.Mkdir(filepath.Join(runWithNovelty, "02_novelty"), 0700); err != nil {
		t.Fatal(err)
	}
	_, err = Run(context.Background(), Options{
		Topic:            "convex analysis",
		RunDir:           runWithNovelty,
		LocalPDFs:        []string{localPDF},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        ext,
	})
	if !errors.Is(err, ErrImmutableRunDir) {
		t.Fatalf("expected ErrImmutableRunDir for existing 02_novelty, got %v", err)
	}

	// 3. Symlink --run-dir -> ErrInput (exit 2).
	realDir := t.TempDir()
	symRunDir := filepath.Join(t.TempDir(), "run-symlink")
	if err := os.Symlink(realDir, symRunDir); err != nil {
		t.Fatal(err)
	}
	_, err = Run(context.Background(), Options{
		Topic:            "convex analysis",
		RunDir:           symRunDir,
		LocalPDFs:        []string{localPDF},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        ext,
	})
	if !errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrInput for symlink --run-dir, got %v", err)
	}

	// 4. Re-run in fresh pre-admission dir replaces drafts atomically; second --write-starter fails closed!
	freshDir := t.TempDir()
	baseOpts := Options{
		Topic:            "convex analysis",
		RunDir:           freshDir,
		LocalPDFs:        []string{localPDF},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        ext,
	}
	if _, err := Run(context.Background(), baseOpts); err != nil {
		t.Fatalf("first run failed: %v", err)
	}
	// Second run without --write-starter succeeds (replaces drafts/extracts/dossier atomically).
	if _, err := Run(context.Background(), baseOpts); err != nil {
		t.Fatalf("re-run in pre-admission dir failed: %v", err)
	}
	// Run with --write-starter succeeds once.
	starterOpts := baseOpts
	starterOpts.WriteStarter = true
	if _, err := Run(context.Background(), starterOpts); err != nil {
		t.Fatalf("first --write-starter failed: %v", err)
	}
	// Second --write-starter fails closed exit 2 because problem.json/Challenge.lean exist.
	if _, err := Run(context.Background(), starterOpts); !errors.Is(err, ErrImmutableRunDir) {
		t.Fatalf("expected ErrImmutableRunDir on second --write-starter, got %v", err)
	}
}

func TestOfflineAndPrivateZeroRemoteCallsAndZeroSourceFailure(t *testing.T) {
	localPDF := filepath.Join(t.TempDir(), "local.pdf")
	if err := os.WriteFile(localPDF, minimalValidPDF("Theorem 1"), 0600); err != nil {
		t.Fatal(err)
	}
	remoteCalls := 0
	tr := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		remoteCalls++
		return makeResponse(http.StatusInternalServerError, "text/plain", "boom", nil), nil
	})
	ext := &mockExtractor{defaultPage: []RawPage{{PhysicalPage: 1, Text: "Theorem 1"}}}

	// 1. --offline-local-only makes 0 remote calls even when --query is supplied.
	_, err := Run(context.Background(), Options{
		Topic:            "duality",
		Queries:          []string{"convex duality"},
		RunDir:           t.TempDir(),
		LocalPDFs:        []string{localPDF},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Transport:        tr,
		Extractor:        ext,
	})
	if err != nil {
		t.Fatalf("offline-local-only failed: %v", err)
	}
	if remoteCalls != 0 {
		t.Fatalf("expected 0 remote calls in --offline-local-only, got %d", remoteCalls)
	}

	// 2. --private without --query makes 0 remote calls and sets private_sources_used=true.
	resPriv, err := Run(context.Background(), Options{
		Topic:          "duality",
		RunDir:         t.TempDir(),
		LocalPDFs:      []string{localPDF},
		MaxPDFs:        5,
		MaxPagesPerPDF: 6,
		Private:        true,
		Transport:      tr,
		Extractor:      ext,
	})
	if err != nil {
		t.Fatalf("--private local-only failed: %v", err)
	}
	if remoteCalls != 0 || !resPriv.Dossier.PrivateSourcesUsed {
		t.Fatalf("expected 0 remote calls and private_sources_used=true, got calls=%d priv=%v", remoteCalls, resPriv.Dossier.PrivateSourcesUsed)
	}

	// 3. Zero sources ingested writes dossier with registry_errors and returns ErrNoSources (exit 1), NO extracts!
	zeroDir := t.TempDir()
	_, err = Run(context.Background(), Options{
		Topic:          "duality",
		Queries:        []string{"convex duality"},
		RunDir:         zeroDir,
		MaxPDFs:        5,
		MaxPagesPerPDF: 6,
		Transport:      tr,
		Extractor:      ext,
	})
	if !errors.Is(err, ErrNoSources) || errors.Is(err, ErrInput) {
		t.Fatalf("expected operational ErrNoSources (not ErrInput), got %v", err)
	}
	if _, statErr := os.Stat(filepath.Join(zeroDir, dossierRelPath)); statErr != nil {
		t.Fatalf("expected intake_dossier.json on zero-source failure: %v", statErr)
	}
	if _, statErr := os.Stat(filepath.Join(zeroDir, extractsRelPath)); !errors.Is(statErr, os.ErrNotExist) {
		t.Fatalf("expected NO source_extracts.md on zero-source failure")
	}
}

func TestPhysicalPageRankingENRUAndScanTruncation(t *testing.T) {
	pages := []RawPage{
		{PhysicalPage: 1, Text: "Title page and acknowledgments."},
		{PhysicalPage: 2, Text: "Теорема 1.1: Сильная двойственность для дискретного управления. Лемма 1.2: Оценка. Доказательство."},
		{PhysicalPage: 3, Text: "Plain bibliography references only."},
		{PhysicalPage: 4, Text: "Theorem 2.3: Adaptive robust control transfer bound. Lemma 2.4: Dual cone property. Proof."},
		{PhysicalPage: 5, Text: "Appendix numerical table."},
	}
	tokens := QueryTokens([]string{"adaptive robust control"})
	verified, excerpts, statements, charCount := SelectAndExtractPages(pages, tokens, 2)
	if !slices.Equal(verified, []int{2, 4}) {
		t.Fatalf("expected strictly ascending top pages [2, 4], got %v", verified)
	}
	if len(excerpts) != 2 || charCount == 0 {
		t.Fatalf("expected 2 excerpts with non-zero char count, got len=%d chars=%d", len(excerpts), charCount)
	}
	if len(statements) < 2 {
		t.Fatalf("expected EN+RU key statements extracted, got %+v", statements)
	}

	// Verify scan_truncated: true in dossier when totalPages > 200.
	localPDF := filepath.Join(t.TempDir(), "long.pdf")
	raw := minimalValidPDF("Theorem 1")
	if err := os.WriteFile(localPDF, raw, 0600); err != nil {
		t.Fatal(err)
	}
	ext := &mockExtractor{
		totalBySHA: map[string]int{sha256Hex(raw): 245},
		pagesBySHA: map[string][]RawPage{
			sha256Hex(raw): {{PhysicalPage: 1, Text: "Theorem 1: First page."}},
		},
	}
	res, err := Run(context.Background(), Options{
		Topic:            "long monograph",
		RunDir:           t.TempDir(),
		LocalPDFs:        []string{localPDF},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        ext,
	})
	if err != nil {
		t.Fatalf("Run failed: %v", err)
	}
	if len(res.Dossier.IngestedSources) != 1 || !res.Dossier.IngestedSources[0].ScanTruncated || res.Dossier.IngestedSources[0].TotalPhysicalPages != 245 {
		t.Fatalf("expected scan_truncated=true and total=245, got %+v", res.Dossier.IngestedSources)
	}

	// Verify symlink 01_intake directory fails closed (ErrInput).
	symIntakeRun := t.TempDir()
	outside := t.TempDir()
	if err := os.Symlink(outside, filepath.Join(symIntakeRun, "01_intake")); err != nil {
		t.Fatal(err)
	}
	if _, err := Run(context.Background(), Options{
		Topic:            "symlink intake guard",
		RunDir:           symIntakeRun,
		LocalPDFs:        []string{localPDF},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        ext,
	}); !errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrInput for symlink 01_intake, got %v", err)
	}

	// Verify Cyrillic UTF-8 2,400-rune boundary (2399, 2400, 2401 runes).
	for _, tc := range []struct {
		name      string
		in        string
		wantRunes int
	}{
		{"below-2399", strings.Repeat("Я", MaxExcerptChars-1), MaxExcerptChars - 1},
		{"exact-2400", strings.Repeat("Я", MaxExcerptChars), MaxExcerptChars},
		{"above-2401", strings.Repeat("Я", MaxExcerptChars+1), MaxExcerptChars},
	} {
		got := CleanExcerpt(tc.in, MaxExcerptChars)
		if !utf8.ValidString(got) {
			t.Fatalf("%s: CleanExcerpt produced invalid UTF-8", tc.name)
		}
		if gotRunes := utf8.RuneCountInString(got); gotRunes != tc.wantRunes {
			t.Fatalf("%s: expected %d runes, got %d", tc.name, tc.wantRunes, gotRunes)
		}
	}
	spacedCyrillic := strings.Repeat("Теорема ", 350) // 2800 runes > 2400 with spaces
	gotSpaced := CleanExcerpt(spacedCyrillic, MaxExcerptChars)
	if !utf8.ValidString(gotSpaced) {
		t.Fatal("spaced Cyrillic CleanExcerpt produced invalid UTF-8")
	}
	if n := utf8.RuneCountInString(gotSpaced); n == 0 || n > MaxExcerptChars {
		t.Fatalf("spaced Cyrillic CleanExcerpt rune count out of bounds: %d", n)
	}
}

func TestStaleArtifactsRemovedOnDNDAndZeroSourceReruns(t *testing.T) {
	localPDF := filepath.Join(t.TempDir(), "seed.pdf")
	if err := os.WriteFile(localPDF, minimalValidPDF("Theorem 1: Seed paper."), 0600); err != nil {
		t.Fatal(err)
	}
	ext := &mockExtractor{defaultPage: []RawPage{{PhysicalPage: 1, Text: "Theorem 1: Seed paper."}}}

	// Case 1: success -> DND rerun (exit 2 / ErrDNDBlocked) removes stale extracts & drafts.
	dndRunDir := t.TempDir()
	if _, err := Run(context.Background(), Options{
		Topic:            "convex duality",
		RunDir:           dndRunDir,
		LocalPDFs:        []string{localPDF},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        ext,
	}); err != nil {
		t.Fatalf("initial success run failed: %v", err)
	}
	for _, rel := range []string{dossierRelPath, extractsRelPath, problemDraftRel, challengeDraftRel} {
		if _, err := os.Stat(filepath.Join(dndRunDir, rel)); err != nil {
			t.Fatalf("expected initial artifact %s to exist: %v", rel, err)
		}
	}
	_, err := Run(context.Background(), Options{
		Topic:          "WOWII conjecture 402 analysis",
		Queries:        []string{"graph theory"},
		RunDir:         dndRunDir,
		MaxPDFs:        5,
		MaxPagesPerPDF: 6,
		Extractor:      ext,
	})
	if !errors.Is(err, ErrDNDBlocked) || !errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrDNDBlocked on rerun, got %v", err)
	}
	dossierRaw, err := os.ReadFile(filepath.Join(dndRunDir, dossierRelPath))
	if err != nil {
		t.Fatalf("expected fresh intake_dossier.json after DND rerun: %v", err)
	}
	var dndDossier Dossier
	if err := json.Unmarshal(dossierRaw, &dndDossier); err != nil {
		t.Fatal(err)
	}
	if len(dndDossier.DNDHits) == 0 || len(dndDossier.IngestedSources) != 0 {
		t.Fatalf("unexpected dossier after DND rerun: %+v", dndDossier)
	}
	for _, stale := range []string{extractsRelPath, problemDraftRel, challengeDraftRel} {
		if _, statErr := os.Stat(filepath.Join(dndRunDir, stale)); !errors.Is(statErr, os.ErrNotExist) {
			t.Fatalf("stale artifact %s survived DND-blocked rerun (statErr=%v)", stale, statErr)
		}
	}

	// Case 2: success -> zero-source rerun (exit 1 / ErrNoSources) removes stale extracts & drafts.
	zeroRunDir := t.TempDir()
	if _, err := Run(context.Background(), Options{
		Topic:            "convex duality",
		RunDir:           zeroRunDir,
		LocalPDFs:        []string{localPDF},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        ext,
	}); err != nil {
		t.Fatalf("initial success run failed: %v", err)
	}
	failTr := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		return makeResponse(http.StatusInternalServerError, "text/plain", "upstream error", nil), nil
	})
	_, err = Run(context.Background(), Options{
		Topic:          "convex duality retry",
		Queries:        []string{"convex duality"},
		RunDir:         zeroRunDir,
		MaxPDFs:        5,
		MaxPagesPerPDF: 6,
		Transport:      failTr,
		Extractor:      ext,
	})
	if !errors.Is(err, ErrNoSources) || errors.Is(err, ErrInput) {
		t.Fatalf("expected ErrNoSources on zero-source rerun, got %v", err)
	}
	zeroRaw, err := os.ReadFile(filepath.Join(zeroRunDir, dossierRelPath))
	if err != nil {
		t.Fatalf("expected fresh intake_dossier.json after zero-source rerun: %v", err)
	}
	var zeroDossier Dossier
	if err := json.Unmarshal(zeroRaw, &zeroDossier); err != nil {
		t.Fatal(err)
	}
	if len(zeroDossier.IngestedSources) != 0 || len(zeroDossier.RegistryErrors) == 0 {
		t.Fatalf("unexpected dossier after zero-source rerun: %+v", zeroDossier)
	}
	for _, stale := range []string{extractsRelPath, problemDraftRel, challengeDraftRel} {
		if _, statErr := os.Stat(filepath.Join(zeroRunDir, stale)); !errors.Is(statErr, os.ErrNotExist) {
			t.Fatalf("stale artifact %s survived zero-source rerun (statErr=%v)", stale, statErr)
		}
	}
}

func TestLocalPathScrubbingOnExtractedPDFContent(t *testing.T) {
	pdfDir := t.TempDir()
	const baseName = "advisor_export_secret_draft.pdf"
	localPDFPath := filepath.Join(pdfDir, baseName)
	raw := minimalValidPDF("Theorem 1.1: Printed path test.")
	if err := os.WriteFile(localPDFPath, raw, 0600); err != nil {
		t.Fatal(err)
	}

	unixHomePrefix := string([]byte{'/', 'h', 'o', 'm', 'e', '/'}) + "alice"
	macHomePrefix := string([]byte{'/', 'U', 's', 'e', 'r', 's', '/'}) + "bob"
	winHomePrefix := "C:" + string([]byte{'\\'}) + "Users" + string([]byte{'\\'}) + "carol"

	pageText := strings.Join([]string{
		"Header export: " + unixHomePrefix + "/My Papers (2025)/PrivateProject/draft copy.pdf",
		"Theorem 1.1: Strong duality from " + localPDFPath + " and " + macHomePrefix + "/My Documents (2025)/Secret Notes/paper copy.tex.",
		"Lemma 1.2: Backup copy at " + winHomePrefix + `\My Documents (2025)\Private Archive\backup copy.pdf.`,
		"See " + unixHomePrefix + "/notes. Theorem 2: optimal control holds.",
		"Notes dir (" + unixHomePrefix + "/unfinished_lab); mirror " + winHomePrefix + `\secret_dir | page 1`,
		"Footer dir: " + pdfDir + " basename: " + baseName,
	}, "\n")

	// Direct ScrubLocalPaths checks for parenthesized extension-terminated paths
	// and sentence-final extensionless prose preservation across OS prefixes.
	for _, tc := range []struct {
		name string
		in   string
		want string
	}{
		{
			name: "unix parenthesized spaces",
			in:   "Export " + unixHomePrefix + "/My Papers (2025)/PrivateProject/draft copy.pdf done",
			want: "Export <redacted-path> done",
		},
		{
			name: "windows parenthesized spaces",
			in:   "Export " + winHomePrefix + `\My Papers (2025)\PrivateProject\draft copy.pdf done`,
			want: "Export <redacted-path> done",
		},
		{
			name: "unix extensionless prose preserved",
			in:   "See " + unixHomePrefix + "/notes. Theorem 2: optimal control holds.",
			want: "See <redacted-path>. Theorem 2: optimal control holds.",
		},
		{
			name: "mac extensionless prose preserved",
			in:   "See " + macHomePrefix + "/notes. Theorem 2: optimal control holds.",
			want: "See <redacted-path>. Theorem 2: optimal control holds.",
		},
		{
			name: "windows extensionless prose preserved",
			in:   "See " + winHomePrefix + `\notes. Theorem 2: optimal control holds.`,
			want: "See <redacted-path>. Theorem 2: optimal control holds.",
		},
		{
			name: "unix prose followed by later pdf preserved",
			in:   "See " + unixHomePrefix + "/notes. Theorem 2: optimal control holds. See appendix.pdf.",
			want: "See <redacted-path>. Theorem 2: optimal control holds. See appendix.pdf.",
		},
		{
			name: "windows prose followed by later pdf preserved",
			in:   "See " + winHomePrefix + `\notes. Theorem 2: optimal control holds. See appendix.pdf.`,
			want: "See <redacted-path>. Theorem 2: optimal control holds. See appendix.pdf.",
		},
		{
			name: "unix dotted version dir with spaces and parens",
			in:   "Exported from " + unixHomePrefix + "/My Papers (2025)/v1.2/draft copy.pdf in appendix.",
			want: "Exported from <redacted-path> in appendix.",
		},
	} {
		if got := ScrubLocalPaths(tc.in, nil); got != tc.want {
			t.Fatalf("%s: ScrubLocalPaths(%q) = %q, want %q", tc.name, tc.in, got, tc.want)
		}
	}

	ext := &mockExtractor{
		pagesBySHA: map[string][]RawPage{
			sha256Hex(raw): {{PhysicalPage: 1, Text: pageText}},
		},
	}

	res, err := Run(context.Background(), Options{
		Topic:            "duality path scrubbing",
		RunDir:           t.TempDir(),
		LocalPDFs:        []string{localPDFPath},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        ext,
	})
	if err != nil {
		t.Fatalf("Run failed: %v", err)
	}

	forbiddenSubstrings := []string{
		unixHomePrefix,
		macHomePrefix,
		winHomePrefix,
		localPDFPath,
		pdfDir,
		baseName,
		"My Papers",
		"(2025)",
		"PrivateProject",
		"draft copy.pdf",
		"My Documents",
		"Secret Notes",
		"paper copy.tex",
		"Private Archive",
		"backup copy.pdf",
		"/notes",
		"unfinished_lab",
		"secret_dir",
	}
	for _, artifact := range []string{res.ExtractsPath, res.DossierPath, res.ProblemDraftPath, res.ChallengeDraftPath} {
		data, err := os.ReadFile(artifact)
		if err != nil {
			t.Fatalf("read %s: %v", artifact, err)
		}
		text := string(data)
		for _, forbidden := range forbiddenSubstrings {
			if strings.Contains(text, forbidden) {
				t.Fatalf("host path fragment %q leaked into %s:\n%s", forbidden, artifact, text)
			}
		}
	}
	for _, expectRedacted := range []string{res.ExtractsPath, res.DossierPath, res.ChallengeDraftPath} {
		data, err := os.ReadFile(expectRedacted)
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(data), "<redacted-path>") {
			t.Fatalf("expected <redacted-path> replacement in %s:\n%s", expectRedacted, string(data))
		}
	}
	extractsText, err := os.ReadFile(res.ExtractsPath)
	if err != nil {
		t.Fatal(err)
	}
	for _, preserved := range []string{
		"Strong duality",
		"Backup copy",
		"See <redacted-path>. Theorem 2: optimal control holds.",
		"Theorem 2: optimal control holds.",
		"| page 1",
	} {
		if !strings.Contains(string(extractsText), preserved) {
			t.Fatalf("expected prose %q preserved in %s:\n%s", preserved, res.ExtractsPath, string(extractsText))
		}
	}
}

func TestRelativeLocalPDFDirDoesNotCorruptOrdinaryWords(t *testing.T) {
	repoRoot, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	workDir := t.TempDir()
	t.Chdir(workDir)

	relPath := filepath.Join("opt", "paper.pdf")
	if err := os.MkdirAll(filepath.Dir(relPath), 0700); err != nil {
		t.Fatal(err)
	}
	raw := minimalValidPDF("Theorem 1.1: optimal control theory and option pricing.")
	if err := os.WriteFile(relPath, raw, 0600); err != nil {
		t.Fatal(err)
	}

	pageText := strings.Join([]string{
		"Theorem 1.1: optimal control theory and option pricing.",
		"Source file: opt/paper.pdf (see also /opt/appendix.tex and opt/extra.tex).",
		"Remark: adopt/keep remains untouched alongside optimal and option.",
	}, "\n")
	ext := &mockExtractor{
		pagesBySHA: map[string][]RawPage{
			sha256Hex(raw): {{PhysicalPage: 1, Text: pageText}},
		},
	}

	res, err := Run(context.Background(), Options{
		RepoRoot:         repoRoot,
		Topic:            "optimal control and option pricing",
		RunDir:           t.TempDir(),
		LocalPDFs:        []string{relPath},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        ext,
	})
	if err != nil {
		t.Fatalf("Run failed: %v", err)
	}

	extractsRaw, err := os.ReadFile(res.ExtractsPath)
	if err != nil {
		t.Fatal(err)
	}
	extracts := string(extractsRaw)
	for _, intact := range []string{"optimal control theory and option pricing", "optimal and option", "adopt/keep"} {
		if !strings.Contains(extracts, intact) {
			t.Fatalf("expected %q to remain 100%% intact in source_extracts.md:\n%s", intact, extracts)
		}
	}
	for _, corruptedOrLeaked := range []string{"<redacted-path>imal", "<redacted-path>ion", "opt/paper.pdf", "/opt/appendix.tex", "opt/extra.tex"} {
		if strings.Contains(extracts, corruptedOrLeaked) {
			t.Fatalf("unexpected corruption or path leak %q in source_extracts.md:\n%s", corruptedOrLeaked, extracts)
		}
	}
	if !strings.Contains(extracts, "<redacted-path>") {
		t.Fatalf("expected opt/paper.pdf to be redacted in source_extracts.md:\n%s", extracts)
	}
}

func TestSelectAndExtractPagesScoresFullPageBeforeTruncation(t *testing.T) {
	// Page 1 has weak boilerplate exceeding MaxExcerptChars (0..3000+ runes) with no
	// query terms or theorem markers.
	page1Text := strings.Repeat("general introductory remarks surveying background context and notation ", 48)
	if utf8.RuneCountInString(page1Text) < 3000 {
		t.Fatalf("expected page1Text >= 3000 runes, got %d", utf8.RuneCountInString(page1Text))
	}

	// Page 2 has >2,500 runes of neutral filler BEFORE the principal Theorem and
	// query terms so truncation before scoring would miss them completely.
	filler := strings.Repeat("preliminary exposition discussing standard conventions and remarks ", 40)
	if utf8.RuneCountInString(filler) <= 2500 {
		t.Fatalf("expected filler > 2500 runes, got %d", utf8.RuneCountInString(filler))
	}
	page2Text := filler + "\nTheorem 4.2: Adaptive robust control achieves strong duality.\nProof: By convex duality and optimal control estimates."

	pages := []RawPage{
		{PhysicalPage: 1, Text: page1Text},
		{PhysicalPage: 2, Text: page2Text},
	}
	tokens := QueryTokens([]string{"adaptive robust control", "strong duality"})

	// Selecting top 1 page MUST pick Page 2 over Page 1.
	topVerified, topExcerpts, topStatements, _ := SelectAndExtractPages(pages, tokens, 1)
	if !slices.Equal(topVerified, []int{2}) {
		t.Fatalf("expected Page 2 to rank above Page 1, got verified=%v", topVerified)
	}
	if len(topExcerpts) != 1 || utf8.RuneCountInString(topExcerpts[0].Text) > MaxExcerptChars {
		t.Fatalf("expected stored excerpt bounded to <= %d runes, got len=%d", MaxExcerptChars, utf8.RuneCountInString(topExcerpts[0].Text))
	}
	foundTheorem := false
	for _, st := range topStatements {
		if st.PhysicalPage == 2 && st.Kind == "Theorem" && strings.Contains(st.Heading, "Theorem 4.2") {
			foundTheorem = true
		}
	}
	if !foundTheorem {
		t.Fatalf("expected Theorem 4.2 after rune 2500 to be extracted in KeyStatements, got %+v", topStatements)
	}

	// Selecting both pages confirms Page 2's score is strictly greater than Page 1's score.
	bothVerified, bothExcerpts, _, _ := SelectAndExtractPages(pages, tokens, 2)
	if !slices.Equal(bothVerified, []int{1, 2}) || len(bothExcerpts) != 2 {
		t.Fatalf("expected both pages [1, 2], got %v", bothVerified)
	}
	if !(bothExcerpts[1].Score > bothExcerpts[0].Score) {
		t.Fatalf("expected Page 2 score (%v) > Page 1 score (%v)", bothExcerpts[1].Score, bothExcerpts[0].Score)
	}
}

func TestMathNetArticleContainerIsolationAndSanitization(t *testing.T) {
	tr := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		switch r.URL.Host {
		case "www.mathnet.ru":
			// Adjacent articles well within 400 bytes:
			// - Article 1: NO PDF, year 2019
			// - Article 2: positive-match PDF, year 2024
			// - Article 3: mismatched-ID PDF only -> rejected
			// - Article 4: unidentified supplement.pdf BEFORE positive-match izv4321.pdf -> prefers izv4321.pdf
			// - Article 5: two unidentified PDFs a.pdf & b.pdf -> do NOT guess (PDFURL == "")
			// - Article 6: sole unidentified PDF paper.pdf -> accepted
			// - Article 7: unidentified supplement.pdf + mismatched izv9999.pdf -> do NOT guess (PDFURL == "")
			return makeResponse(http.StatusOK, "text/html; charset=utf-8", `<html><body>
<div class="result"><a href="/eng/izv/1111">Article One Without PDF</a> (2019)</div>
<div class="result"><a href="/eng/izv/5678">Article Two With PDF</a> (2024) <a href="/links/abc/izv5678.pdf">PDF</a></div>
<div class="result"><a href="/eng/izv/7777">Article Three Mismatched PDF</a> (2021) <a href="/links/abc/izv9999.pdf">Wrong PDF</a></div>
<div class="result"><a href="/eng/izv/4321">Article Four Supplement Before Match</a> (2023) <a href="/links/abc/supplement.pdf">Supplement</a> <a href="/links/abc/izv4321.pdf">Article PDF</a></div>
<div class="result"><a href="/eng/izv/8888">Article Five Two Unidentified PDFs</a> (2022) <a href="/links/abc/a.pdf">A</a> <a href="/links/abc/b.pdf">B</a></div>
<div class="result"><a href="/eng/izv/6666">Article Six Sole Unidentified PDF</a> (2020) <a href="/links/abc/paper.pdf">PDF</a></div>
<div class="result"><a href="/eng/izv/3333">Article Seven Unidentified Plus Mismatch</a> (2020) <a href="/links/abc/supplement.pdf">Supp</a> <a href="/links/abc/izv9999.pdf">Wrong</a></div>
</body></html>`, nil), nil
		case "optimization-online.org":
			return makeResponse(http.StatusOK, "text/html", `<html><body>
<article><h2><a href="https://optimization-online.org/2024/02/rel/">Relative PDF Preprint</a></h2>
<a href="/wp-content/uploads/2024/02/rel.pdf?ver=2">Download PDF</a> 2024</article>
<article><h2><a href="https://optimization-online.org/2024/02/bad/">Protocol Relative Rejected</a></h2>
<a href="//evil.example.org/evil.pdf">Bad</a> 2024</article>
</body></html>`, nil), nil
		case "api.archives-ouvertes.fr":
			return makeResponse(http.StatusOK, "application/json", `{
  "response": {"docs": [{"halId_s": "hal-04000099\ncanonical_id: arxiv:9999.99999", "title_s": ["HAL Newline Test"], "producedDateY_i": 2024}]}
}`, nil), nil
		case "api.zbmath.org":
			return makeResponse(http.StatusNotFound, "application/json", `{"status":{"status_code":404,"internal_code":"successful access. No results found."},"result":null}`, nil), nil
		case "export.arxiv.org":
			return makeResponse(http.StatusOK, "application/atom+xml", `<?xml version="1.0"?><feed></feed>`, nil), nil
		default:
			return makeResponse(http.StatusOK, "application/json", `{"results":[],"message":{"items":[]},"notes":[]}`, nil), nil
		}
	})

	_, cands, regErrs := DiscoverCandidates(context.Background(), []string{"optimal control"}, tr, novelty.RegistryCredentials{})
	if len(regErrs) != 0 {
		t.Fatalf("unexpected registry errors: %+v", regErrs)
	}

	byID := map[string]Candidate{}
	var optOnlineCands []Candidate
	var halCand *Candidate
	for _, c := range cands {
		byID[c.SourceID] = c
		if c.Registry == "optimization_online" {
			optOnlineCands = append(optOnlineCands, c)
		}
		if c.Registry == "hal" {
			cc := c
			halCand = &cc
		}
	}

	art1, ok := byID["mathnet:izv/1111"]
	if !ok {
		t.Fatalf("missing mathnet:izv/1111 in %+v", cands)
	}
	if art1.PDFURL != "" || art1.Year != 2019 {
		t.Fatalf("Article 1 borrowed PDF or year from Article 2: got PDFURL=%q Year=%d (want empty, 2019)", art1.PDFURL, art1.Year)
	}

	art2, ok := byID["mathnet:izv/5678"]
	if !ok {
		t.Fatalf("missing mathnet:izv/5678 in %+v", cands)
	}
	if art2.PDFURL != "https://www.mathnet.ru/links/abc/izv5678.pdf" || art2.Year != 2024 {
		t.Fatalf("Article 2 mismatch: got PDFURL=%q Year=%d", art2.PDFURL, art2.Year)
	}

	art3, ok := byID["mathnet:izv/7777"]
	if !ok {
		t.Fatalf("missing mathnet:izv/7777 in %+v", cands)
	}
	if art3.PDFURL != "" || art3.Year != 2021 {
		t.Fatalf("Article 3 accepted mismatched-ID PDF: got PDFURL=%q Year=%d", art3.PDFURL, art3.Year)
	}

	art4, ok := byID["mathnet:izv/4321"]
	if !ok {
		t.Fatalf("missing mathnet:izv/4321 in %+v", cands)
	}
	if art4.PDFURL != "https://www.mathnet.ru/links/abc/izv4321.pdf" || art4.Year != 2023 {
		t.Fatalf("Article 4 did not prefer positive article-ID PDF over supplement.pdf: got PDFURL=%q Year=%d", art4.PDFURL, art4.Year)
	}

	art5, ok := byID["mathnet:izv/8888"]
	if !ok {
		t.Fatalf("missing mathnet:izv/8888 in %+v", cands)
	}
	if art5.PDFURL != "" || art5.Year != 2022 {
		t.Fatalf("Article 5 guessed among two unidentified PDFs: got PDFURL=%q Year=%d (want empty, 2022)", art5.PDFURL, art5.Year)
	}

	art6, ok := byID["mathnet:izv/6666"]
	if !ok {
		t.Fatalf("missing mathnet:izv/6666 in %+v", cands)
	}
	if art6.PDFURL != "https://www.mathnet.ru/links/abc/paper.pdf" || art6.Year != 2020 {
		t.Fatalf("Article 6 rejected sole unidentified PDF: got PDFURL=%q Year=%d", art6.PDFURL, art6.Year)
	}

	art7, ok := byID["mathnet:izv/3333"]
	if !ok {
		t.Fatalf("missing mathnet:izv/3333 in %+v", cands)
	}
	if art7.PDFURL != "" || art7.Year != 2020 {
		t.Fatalf("Article 7 guessed when multiple PDFs had no positive match: got PDFURL=%q Year=%d", art7.PDFURL, art7.Year)
	}

	// Verify Optimization Online relative PDF + query suffix resolution and protocol-relative rejection.
	if len(optOnlineCands) != 2 {
		t.Fatalf("expected 2 optimization_online candidates, got %+v", optOnlineCands)
	}
	if optOnlineCands[0].PDFURL != "https://optimization-online.org/wp-content/uploads/2024/02/rel.pdf?ver=2" {
		t.Fatalf("relative Optimization Online PDF not resolved: got %q", optOnlineCands[0].PDFURL)
	}
	if optOnlineCands[1].PDFURL != "" {
		t.Fatalf("protocol-relative URL should be rejected, got %q", optOnlineCands[1].PDFURL)
	}

	// Verify SourceID newline injection is flattened by cleanSingleLine in sanitizeCandidate.
	if halCand == nil {
		t.Fatal("missing HAL candidate")
	}
	if strings.ContainsAny(halCand.SourceID, "\r\n") {
		t.Fatalf("newline survived in Candidate.SourceID: %q", halCand.SourceID)
	}
}

func TestMathNetTruncatedContainerGuard(t *testing.T) {
	longAbstract := strings.Repeat("abstract exposition on adaptive optimal control and convex duality ", 50)
	if len(longAbstract) <= mathnetContainerMaxTailBytes {
		t.Fatalf("expected longAbstract > %d bytes, got %d", mathnetContainerMaxTailBytes, len(longAbstract))
	}

	// Direct mathnetContainerSlice completeness checks.
	shortHTML := `<div class="result"><a href="/eng/izv/1001">Short</a> (2023) <a href="/links/abc/paper.pdf">PDF</a></div>`
	shortAnchorStart := strings.Index(shortHTML, "<a ")
	shortAnchorEnd := strings.Index(shortHTML, "</a>") + len("</a>")
	if _, complete := mathnetContainerSlice(shortHTML, shortAnchorStart, shortAnchorEnd, len(shortHTML)); !complete {
		t.Fatal("expected short closed container to report complete == true")
	}
	truncHTML := `<div class="result"><a href="/eng/izv/4321">Long</a> (2023) <a href="/links/abc/supplement.pdf">Supp</a> <p>` + longAbstract + `</p> <a href="/links/abc/izv4321.pdf">PDF</a></div>`
	truncAnchorStart := strings.Index(truncHTML, "<a ")
	truncAnchorEnd := strings.Index(truncHTML, "</a>") + len("</a>")
	if _, complete := mathnetContainerSlice(truncHTML, truncAnchorStart, truncAnchorEnd, len(truncHTML)); complete {
		t.Fatal("expected >cap truncated container to report complete == false")
	}

	// Full DiscoverCandidates fixtures with >cap-byte containers:
	// (a) izv/4321: supplement.pdf early, >cap abstract, matching izv4321.pdf after cap -> MUST NOT choose supplement.pdf.
	// (b) izv/4322: supplement.pdf early, >cap abstract, second unidentified other.pdf after cap -> PDFURL == "".
	// (c) izv/4323: supplement.pdf + positively matching izv4323.pdf before cap, >cap abstract -> accepts positive match izv4323.pdf.
	tr := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		switch r.URL.Host {
		case "www.mathnet.ru":
			htmlBody := `<html><body>` +
				`<div class="result"><a href="/eng/izv/4321">Long Container Supplement Before Match</a> (2023) <a href="/links/abc/supplement.pdf">Supplement</a> <p>` + longAbstract + `</p> <a href="/links/abc/izv4321.pdf">Article PDF</a></div>` +
				`<div class="result"><a href="/eng/izv/4322">Long Container Two Unidentified PDFs</a> (2023) <a href="/links/abc/supplement.pdf">Supplement</a> <p>` + longAbstract + `</p> <a href="/links/abc/other.pdf">Other PDF</a></div>` +
				`<div class="result"><a href="/eng/izv/4323">Long Container Early Positive Match</a> (2023) <a href="/links/abc/supplement.pdf">Supplement</a> <a href="/links/abc/izv4323.pdf">Article PDF</a> <p>` + longAbstract + `</p></div>` +
				`</body></html>`
			return makeResponse(http.StatusOK, "text/html; charset=utf-8", htmlBody, nil), nil
		case "optimization-online.org":
			return makeResponse(http.StatusOK, "text/html", `<html><body></body></html>`, nil), nil
		case "api.zbmath.org":
			return makeResponse(http.StatusNotFound, "application/json", `{"status":{"status_code":404,"internal_code":"successful access. No results found."},"result":null}`, nil), nil
		case "export.arxiv.org":
			return makeResponse(http.StatusOK, "application/atom+xml", `<?xml version="1.0"?><feed></feed>`, nil), nil
		default:
			return makeResponse(http.StatusOK, "application/json", `{"results":[],"message":{"items":[]},"notes":[],"response":{"docs":[]}}`, nil), nil
		}
	})

	_, cands, regErrs := DiscoverCandidates(context.Background(), []string{"optimal control"}, tr, novelty.RegistryCredentials{})
	if len(regErrs) != 0 {
		t.Fatalf("unexpected registry errors: %+v", regErrs)
	}
	byID := map[string]Candidate{}
	for _, c := range cands {
		byID[c.SourceID] = c
	}

	artA, ok := byID["mathnet:izv/4321"]
	if !ok {
		t.Fatalf("missing mathnet:izv/4321 in %+v", cands)
	}
	if artA.PDFURL != "" {
		t.Fatalf("truncated container (a) must not mistakenly choose supplement.pdf: got PDFURL=%q", artA.PDFURL)
	}

	artB, ok := byID["mathnet:izv/4322"]
	if !ok {
		t.Fatalf("missing mathnet:izv/4322 in %+v", cands)
	}
	if artB.PDFURL != "" {
		t.Fatalf("truncated container (b) must not apply single-unidentified fallback: got PDFURL=%q", artB.PDFURL)
	}

	artC, ok := byID["mathnet:izv/4323"]
	if !ok {
		t.Fatalf("missing mathnet:izv/4323 in %+v", cands)
	}
	if artC.PDFURL != "https://www.mathnet.ru/links/abc/izv4323.pdf" {
		t.Fatalf("truncated container (c) should still accept positively matching article-ID PDF: got PDFURL=%q", artC.PDFURL)
	}
}

func TestImageOnlyAndMixedTextImagePDFs(t *testing.T) {
	// 1. Mixed text + image PDF: only non-empty text pages enter verified_pages and excerpt_char_count.
	mixedPath := filepath.Join(t.TempDir(), "mixed.pdf")
	mixedRaw := minimalValidPDF("Theorem 1.1: Real text.")
	if err := os.WriteFile(mixedPath, mixedRaw, 0600); err != nil {
		t.Fatal(err)
	}
	mixedExt := &mockExtractor{
		pagesBySHA: map[string][]RawPage{
			sha256Hex(mixedRaw): {
				{PhysicalPage: 1, Text: ""},
				{PhysicalPage: 2, Text: "Theorem 1.1: Strong duality holds."},
				{PhysicalPage: 3, Text: "   \n\t\r\n  "},
				{PhysicalPage: 4, Text: "Proof of Theorem 1.1 is complete."},
			},
		},
	}
	mixedRes, err := Run(context.Background(), Options{
		Topic:            "mixed pdf test",
		RunDir:           t.TempDir(),
		LocalPDFs:        []string{mixedPath},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        mixedExt,
	})
	if err != nil {
		t.Fatalf("mixed text+image PDF failed: %v", err)
	}
	if len(mixedRes.Dossier.IngestedSources) != 1 {
		t.Fatalf("expected 1 ingested source, got %d", len(mixedRes.Dossier.IngestedSources))
	}
	src := mixedRes.Dossier.IngestedSources[0]
	if !slices.Equal(src.VerifiedPages, []int{2, 4}) {
		t.Fatalf("expected verified_pages [2, 4] (excluding empty image pages 1, 3), got %v", src.VerifiedPages)
	}
	wantChars := utf8.RuneCountInString("Theorem 1.1: Strong duality holds.") + utf8.RuneCountInString("Proof of Theorem 1.1 is complete.")
	if src.ExcerptCharCount != wantChars {
		t.Fatalf("expected exact excerpt_char_count=%d, got %d", wantChars, src.ExcerptCharCount)
	}
	extractsRaw, err := os.ReadFile(mixedRes.ExtractsPath)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(extractsRaw), "no extractable text layer") {
		t.Fatalf("fabricated placeholder text must never appear in source_extracts.md:\n%s", string(extractsRaw))
	}

	// 2. Pure image-only local PDF -> NOT added to ingested_sources, recorded in fetch_errors, returns ErrNoSources!
	scanPath := filepath.Join(t.TempDir(), "scanned_only.pdf")
	scanRaw := minimalValidPDF("")
	if err := os.WriteFile(scanPath, scanRaw, 0600); err != nil {
		t.Fatal(err)
	}
	scanExt := &mockExtractor{
		pagesBySHA: map[string][]RawPage{
			sha256Hex(scanRaw): {
				{PhysicalPage: 1, Text: ""},
				{PhysicalPage: 2, Text: " \t\n "},
			},
		},
	}
	localScanRun := t.TempDir()
	localScanRes, err := Run(context.Background(), Options{
		Topic:            "scanned monograph",
		RunDir:           localScanRun,
		LocalPDFs:        []string{scanPath},
		MaxPDFs:          5,
		MaxPagesPerPDF:   6,
		OfflineLocalOnly: true,
		Extractor:        scanExt,
	})
	if !errors.Is(err, ErrNoSources) {
		t.Fatalf("expected ErrNoSources for pure image-only local PDF, got %v", err)
	}
	if len(localScanRes.Dossier.IngestedSources) != 0 {
		t.Fatalf("pure image-only local PDF must not enter ingested_sources: %+v", localScanRes.Dossier.IngestedSources)
	}
	if len(localScanRes.Dossier.FetchErrors) != 1 || !strings.Contains(localScanRes.Dossier.FetchErrors[0].Error, "no extractable text layer") {
		t.Fatalf("expected 'no extractable text layer' fetch_error for image-only local PDF, got %+v", localScanRes.Dossier.FetchErrors)
	}
	if _, statErr := os.Stat(filepath.Join(localScanRun, extractsRelPath)); !errors.Is(statErr, os.ErrNotExist) {
		t.Fatalf("expected NO source_extracts.md for image-only local PDF")
	}

	// 3. Pure image-only remote PDF -> NOT added to ingested_sources, recorded in fetch_errors, returns ErrNoSources!
	remoteScanTr := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		switch r.URL.Host {
		case "export.arxiv.org":
			return makeResponse(http.StatusOK, "application/atom+xml", `<?xml version="1.0"?>
<feed xmlns="http://www.w3.org/2005/Atom">
  <entry><id>http://arxiv.org/abs/2405.00001</id><title>Scanned Remote Paper</title><published>2024-05-01</published></entry>
</feed>`, nil), nil
		case "arxiv.org":
			return &http.Response{
				StatusCode: http.StatusOK,
				Header:     http.Header{"Content-Type": []string{"application/pdf"}},
				Body:       io.NopCloser(bytes.NewReader(scanRaw)),
			}, nil
		case "api.zbmath.org":
			return makeResponse(http.StatusNotFound, "application/json", `{"status":{"status_code":404,"internal_code":"successful access. No results found."},"result":null}`, nil), nil
		default:
			return makeResponse(http.StatusOK, "application/json", `{"results":[],"message":{"items":[]},"notes":[],"response":{"docs":[]}}`, nil), nil
		}
	})
	remoteScanRun := t.TempDir()
	remoteScanRes, err := Run(context.Background(), Options{
		Topic:          "scanned remote paper",
		Queries:        []string{"scanned monograph"},
		RunDir:         remoteScanRun,
		MaxPDFs:        5,
		MaxPagesPerPDF: 6,
		Transport:      remoteScanTr,
		Extractor:      scanExt,
	})
	if !errors.Is(err, ErrNoSources) {
		t.Fatalf("expected ErrNoSources for pure image-only remote PDF, got %v", err)
	}
	if len(remoteScanRes.Dossier.IngestedSources) != 0 {
		t.Fatalf("pure image-only remote PDF must not enter ingested_sources: %+v", remoteScanRes.Dossier.IngestedSources)
	}
	foundSkip := false
	for _, fe := range remoteScanRes.Dossier.FetchErrors {
		if fe.SourceID == "arxiv:2405.00001" && strings.Contains(fe.Error, "no extractable text layer") {
			foundSkip = true
		}
	}
	if !foundSkip {
		t.Fatalf("expected 'no extractable text layer' fetch_error for remote image-only PDF, got %+v", remoteScanRes.Dossier.FetchErrors)
	}
	if _, statErr := os.Stat(filepath.Join(remoteScanRun, extractsRelPath)); !errors.Is(statErr, os.ErrNotExist) {
		t.Fatalf("expected NO source_extracts.md for image-only remote PDF")
	}
}

type barrierExtractor struct {
	pagesBySHA map[string][]RawPage
	onEnter    func()
}

func (b *barrierExtractor) ExtractPages(_ context.Context, pdfBytes []byte, _ int) (int, []RawPage, error) {
	if b.onEnter != nil {
		b.onEnter()
	}
	pages := b.pagesBySHA[sha256Hex(pdfBytes)]
	return len(pages), pages, nil
}

func TestConcurrentRunDirSerializationAndConsistency(t *testing.T) {
	pdfDir := t.TempDir()
	pdfA := filepath.Join(pdfDir, "run_a.pdf")
	pdfB := filepath.Join(pdfDir, "run_b.pdf")
	rawA := minimalValidPDF("Theorem A: First concurrent source.")
	rawB := minimalValidPDF("Theorem B: Second concurrent source with extra content.")
	if err := os.WriteFile(pdfA, rawA, 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(pdfB, rawB, 0600); err != nil {
		t.Fatal(err)
	}

	sharedRunDir := t.TempDir()
	for round := 0; round < 4; round++ {
		ready := make(chan struct{}, 2)
		release := make(chan struct{})
		ext := &barrierExtractor{
			pagesBySHA: map[string][]RawPage{
				sha256Hex(rawA): {{PhysicalPage: 1, Text: fmt.Sprintf("Theorem A.%d: Convex duality.", round)}},
				sha256Hex(rawB): {{PhysicalPage: 1, Text: fmt.Sprintf("Theorem B.%d: Robust optimal control transfer.", round)}},
			},
			onEnter: func() {
				ready <- struct{}{}
				<-release
			},
		}

		errs := make(chan error, 2)
		go func() {
			_, err := Run(context.Background(), Options{
				Topic:            fmt.Sprintf("topic-alpha-%d", round),
				RunDir:           sharedRunDir,
				LocalPDFs:        []string{pdfA},
				MaxPDFs:          5,
				MaxPagesPerPDF:   6,
				OfflineLocalOnly: true,
				Extractor:        ext,
			})
			errs <- err
		}()
		go func() {
			_, err := Run(context.Background(), Options{
				Topic:            fmt.Sprintf("topic-beta-%d", round),
				RunDir:           sharedRunDir,
				LocalPDFs:        []string{pdfB},
				MaxPDFs:          5,
				MaxPagesPerPDF:   6,
				OfflineLocalOnly: true,
				Extractor:        ext,
			})
			errs <- err
		}()

		// Wait until both overlapping invocations have passed initial immutability checks and reached extraction.
		<-ready
		<-ready
		close(release)

		for i := 0; i < 2; i++ {
			if err := <-errs; err != nil {
				t.Fatalf("round %d concurrent Run failed: %v", round, err)
			}
		}

		// Persisted artifact set MUST be 100% internally consistent!
		extractsRaw, err := os.ReadFile(filepath.Join(sharedRunDir, extractsRelPath))
		if err != nil {
			t.Fatal(err)
		}
		dossierRaw, err := os.ReadFile(filepath.Join(sharedRunDir, dossierRelPath))
		if err != nil {
			t.Fatal(err)
		}
		problemRaw, err := os.ReadFile(filepath.Join(sharedRunDir, problemDraftRel))
		if err != nil {
			t.Fatal(err)
		}
		challengeRaw, err := os.ReadFile(filepath.Join(sharedRunDir, challengeDraftRel))
		if err != nil {
			t.Fatal(err)
		}

		var persistedDossier Dossier
		if err := json.Unmarshal(dossierRaw, &persistedDossier); err != nil {
			t.Fatal(err)
		}
		if gotSHA := sha256Hex(extractsRaw); gotSHA != persistedDossier.SourceExtractsSHA256 {
			t.Fatalf("round %d inconsistent artifact set: sha256(source_extracts.md)=%s != dossier.SourceExtractsSHA256=%s", round, gotSHA, persistedDossier.SourceExtractsSHA256)
		}
		if !strings.Contains(string(extractsRaw), "Topic: "+persistedDossier.Topic) {
			t.Fatalf("round %d extracts topic mismatch with dossier topic %q", round, persistedDossier.Topic)
		}
		var persistedProblem admission.Problem
		if err := novelty.Decode(problemRaw, &persistedProblem); err != nil {
			t.Fatalf("round %d invalid problem.draft.json: %v", round, err)
		}
		if persistedProblem.Title != persistedDossier.Topic {
			t.Fatalf("round %d problem.draft.json Title=%q != dossier.Topic=%q", round, persistedProblem.Title, persistedDossier.Topic)
		}
		if persistedProblem.ChallengeSHA256 != sha256Hex(challengeRaw) {
			t.Fatalf("round %d inconsistent Challenge.draft.lean hash in problem.draft.json", round)
		}
	}

	// Also verify concurrent --write-starter invocations serialize cleanly:
	// exactly one succeeds and the second fails closed with ErrImmutableRunDir!
	starterDir := t.TempDir()
	ready := make(chan struct{}, 2)
	release := make(chan struct{})
	extStarter := &barrierExtractor{
		pagesBySHA: map[string][]RawPage{
			sha256Hex(rawA): {{PhysicalPage: 1, Text: "Theorem A: Starter race."}},
			sha256Hex(rawB): {{PhysicalPage: 1, Text: "Theorem B: Starter race."}},
		},
		onEnter: func() {
			ready <- struct{}{}
			<-release
		},
	}
	starterErrs := make(chan error, 2)
	for _, pair := range []struct {
		topic string
		pdf   string
	}{
		{"starter-a", pdfA},
		{"starter-b", pdfB},
	} {
		go func(topic, pdf string) {
			_, err := Run(context.Background(), Options{
				Topic:            topic,
				RunDir:           starterDir,
				LocalPDFs:        []string{pdf},
				MaxPDFs:          5,
				MaxPagesPerPDF:   6,
				OfflineLocalOnly: true,
				WriteStarter:     true,
				Extractor:        extStarter,
			})
			starterErrs <- err
		}(pair.topic, pair.pdf)
	}
	<-ready
	<-ready
	close(release)

	var okCount, immCount int
	for i := 0; i < 2; i++ {
		err := <-starterErrs
		switch {
		case err == nil:
			okCount++
		case errors.Is(err, ErrImmutableRunDir):
			immCount++
		default:
			t.Fatalf("unexpected concurrent --write-starter error: %v", err)
		}
	}
	if okCount != 1 || immCount != 1 {
		t.Fatalf("expected 1 success and 1 ErrImmutableRunDir for concurrent --write-starter, got ok=%d imm=%d", okCount, immCount)
	}
}
