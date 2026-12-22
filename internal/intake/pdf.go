package intake

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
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
	"regexp"
	"slices"
	"strconv"
	"strings"
	"syscall"
	"time"
	"unicode"

	"autoresearcher/internal/intake/evidence"
	"autoresearcher/internal/novelty"
)

// AllowedPDFHosts is the closed allowlist of academic PDF download hosts.
var AllowedPDFHosts = evidence.PDFHosts()

// excludedPublicPrefixes matches internal/paper/bibverify.go:659-672 verbatim.
var excludedPublicPrefixes = [...]netip.Prefix{
	netip.MustParsePrefix("0.0.0.0/8"),
	netip.MustParsePrefix("100.64.0.0/10"),
	netip.MustParsePrefix("192.0.0.0/24"),
	netip.MustParsePrefix("192.0.2.0/24"),
	netip.MustParsePrefix("198.18.0.0/15"),
	netip.MustParsePrefix("198.51.100.0/24"),
	netip.MustParsePrefix("203.0.113.0/24"),
	netip.MustParsePrefix("240.0.0.0/4"),
	netip.MustParsePrefix("64:ff9b::/96"),
	netip.MustParsePrefix("64:ff9b:1::/48"),
	netip.MustParsePrefix("100::/64"),
	netip.MustParsePrefix("2001:db8::/32"),
}

// AllowedPublicIP returns true only for globally routable, non-private, non-reserved
// unicast IP addresses after unmapping IPv4-mapped IPv6 addresses.
func AllowedPublicIP(ip netip.Addr) bool {
	ip = ip.Unmap()
	if !ip.IsValid() || !ip.IsGlobalUnicast() || ip.IsPrivate() {
		return false
	}
	for _, prefix := range excludedPublicPrefixes {
		if prefix.Contains(ip) {
			return false
		}
	}
	return true
}

// ValidateRemoteURL enforces HTTPS-only, port 443-only, zero userinfo,
// control-free URLs targeting an explicitly allowlisted host.
func ValidateRemoteURL(rawURL string, allowedHosts []string) (*url.URL, error) {
	if rawURL == "" {
		return nil, errors.New("empty URL")
	}
	if strings.IndexFunc(rawURL, func(r rune) bool { return unicode.IsSpace(r) || unicode.IsControl(r) }) >= 0 {
		return nil, errors.New("URL contains whitespace or control characters")
	}
	u, err := url.Parse(rawURL)
	if err != nil {
		return nil, errors.New("malformed URL")
	}
	if u.Scheme != "https" {
		return nil, fmt.Errorf("disallowed URL scheme %q (https required)", u.Scheme)
	}
	if u.User != nil {
		return nil, errors.New("URL userinfo is forbidden")
	}
	port := u.Port()
	if port != "" && port != "443" {
		return nil, fmt.Errorf("disallowed URL port %q (443 required)", port)
	}
	host := strings.ToLower(u.Hostname())
	if host == "" || !slices.Contains(allowedHosts, host) {
		return nil, fmt.Errorf("host %q is not in allowlist", host)
	}
	return u, nil
}

type ipLookupFunc func(ctx context.Context, network, host string) ([]netip.Addr, error)
type rawDialFunc func(ctx context.Context, network, addr string) (net.Conn, error)

func safeDialContext(allowedHosts []string, lookup ipLookupFunc, dial rawDialFunc) func(context.Context, string, string) (net.Conn, error) {
	if lookup == nil {
		lookup = net.DefaultResolver.LookupNetIP
	}
	if dial == nil {
		var d net.Dialer
		dial = d.DialContext
	}
	return func(ctx context.Context, network, addr string) (net.Conn, error) {
		host, port, err := net.SplitHostPort(addr)
		if err != nil || port != "443" || !slices.Contains(allowedHosts, strings.ToLower(host)) {
			return nil, errors.New("disallowed dial host or port")
		}
		ips, err := lookup(ctx, "ip", host)
		if err != nil {
			return nil, err
		}
		var lastErr error
		allowedCount := 0
		for _, ip := range ips {
			if !AllowedPublicIP(ip) {
				continue
			}
			allowedCount++
			conn, derr := dial(ctx, network, net.JoinHostPort(ip.Unmap().String(), port))
			if derr == nil {
				return conn, nil
			}
			lastErr = derr
		}
		if allowedCount == 0 {
			return nil, errors.New("resolved address blocked by SSRF policy")
		}
		if lastErr != nil {
			return nil, lastErr
		}
		return nil, errors.New("dial failed")
	}
}

func newSafeHTTPTransport(allowedHosts []string, lookup ipLookupFunc, dial rawDialFunc) *http.Transport {
	return &http.Transport{
		Proxy:                 nil, // Explicitly disable ambient HTTP proxies.
		DialContext:           safeDialContext(allowedHosts, lookup, dial),
		IdleConnTimeout:       30 * time.Second,
		TLSHandshakeTimeout:   10 * time.Second,
		ResponseHeaderTimeout: 15 * time.Second,
	}
}

func scrubSecret(creds novelty.RegistryCredentials, s string) string {
	if creds.ContainsSecret(s) {
		return "<redacted-secret>"
	}
	return s
}

func sanitizeTransportError(creds novelty.RegistryCredentials, err error, requestURL string) string {
	if err == nil {
		return ""
	}
	cause := err
	var ue *url.Error
	if errors.As(err, &ue) && ue != nil && ue.Err != nil {
		if ue.URL == requestURL || creds.ContainsSecret(ue.URL) {
			cause = ue.Err
		}
	}
	msg := cause.Error()
	if creds.ContainsSecret(msg) {
		return "<redacted-secret>"
	}
	return msg
}

func newPDFClient(transport http.RoundTripper, creds novelty.RegistryCredentials) *http.Client {
	if transport == nil {
		transport = newSafeHTTPTransport(AllowedPDFHosts, nil, nil)
	}
	return &http.Client{
		Transport: transport,
		Timeout:   PDFDownloadTimeout,
		CheckRedirect: func(req *http.Request, via []*http.Request) error {
			if len(via) > MaxRedirects {
				return errors.New("exceeded maximum redirect limit")
			}
			if creds.ContainsSecret(req.URL.String()) {
				return errors.New("<redacted-secret>")
			}
			if _, err := ValidateRemoteURL(req.URL.String(), AllowedPDFHosts); err != nil {
				return fmt.Errorf("redirect blocked: %w", err)
			}
			return nil
		},
	}
}

// DownloadRemotePDF fetches a remote OA PDF subject to strict SSRF, allowlist,
// redirect, byte-cap (32 MiB), and %PDF- magic enforcement.
func DownloadRemotePDF(ctx context.Context, transport http.RoundTripper, rawURL string, creds novelty.RegistryCredentials) ([]byte, string, error) {
	if creds.ContainsSecret(rawURL) {
		return nil, "", errors.New("<redacted-secret>")
	}
	u, err := ValidateRemoteURL(rawURL, AllowedPDFHosts)
	if err != nil {
		return nil, "", errors.New(scrubSecret(creds, err.Error()))
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, u.String(), nil)
	if err != nil {
		return nil, "", errors.New(scrubSecret(creds, err.Error()))
	}
	req.Header.Set("User-Agent", "Autoresearcher/0.5 (+https://github.com/amidrent/autoresearcher)")
	req.Header.Set("Accept", "application/pdf")

	client := newPDFClient(transport, creds)
	res, err := client.Do(req)
	if err != nil {
		return nil, "", errors.New(sanitizeTransportError(creds, err, u.String()))
	}
	defer res.Body.Close()

	if creds.ContainsSecret(res.Header.Get("Location")) {
		return nil, "", errors.New("<redacted-secret>")
	}
	if res.StatusCode != http.StatusOK {
		return nil, "", fmt.Errorf("HTTP status %d", res.StatusCode)
	}
	raw, err := io.ReadAll(io.LimitReader(res.Body, MaxRemotePDFBytes+1))
	if err != nil {
		return nil, "", errors.New(scrubSecret(creds, err.Error()))
	}
	if len(raw) == 0 {
		return nil, "", errors.New("empty PDF response")
	}
	if len(raw) > MaxRemotePDFBytes {
		return nil, "", errors.New("remote PDF exceeds 32 MiB limit")
	}
	if !bytes.HasPrefix(raw, []byte("%PDF-")) {
		return nil, "", errors.New("remote response missing %PDF- magic header")
	}
	return raw, sha256Hex(raw), nil
}

func sha256Hex(data []byte) string {
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:])
}

// ReadLocalPDF opens a local PDF using O_RDONLY|O_NOFOLLOW|O_NONBLOCK, verifies
// on the opened FD that it is a single-link regular file <= 64 MiB with a %PDF-
// magic header, and computes its SHA-256 digest without ever exposing host paths.
func ReadLocalPDF(path string, index int) ([]byte, string, error) {
	if strings.TrimSpace(path) == "" {
		return nil, "", inputErrorf("local-pdf #%d: empty path", index)
	}
	f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, "", inputErrorf("local-pdf #%d: unreadable, missing, or symlink", index)
	}
	defer f.Close()

	st, err := f.Stat()
	if err != nil {
		return nil, "", inputErrorf("local-pdf #%d: cannot stat opened file", index)
	}
	if !st.Mode().IsRegular() {
		return nil, "", inputErrorf("local-pdf #%d: not a regular file (FIFO/device/directory rejected)", index)
	}
	sysStat, ok := st.Sys().(*syscall.Stat_t)
	if !ok || sysStat.Nlink != 1 {
		return nil, "", inputErrorf("local-pdf #%d: hard-linked file rejected (Nlink must be 1)", index)
	}
	if st.Size() <= 0 {
		return nil, "", inputErrorf("local-pdf #%d: file is empty", index)
	}
	if st.Size() > MaxLocalPDFBytes {
		return nil, "", inputErrorf("local-pdf #%d: exceeds 64 MiB limit", index)
	}
	raw, err := io.ReadAll(io.LimitReader(f, MaxLocalPDFBytes+1))
	if err != nil {
		return nil, "", inputErrorf("local-pdf #%d: read error", index)
	}
	if len(raw) == 0 || int64(len(raw)) > MaxLocalPDFBytes {
		return nil, "", inputErrorf("local-pdf #%d: empty or exceeds 64 MiB limit", index)
	}
	if !bytes.HasPrefix(raw, []byte("%PDF-")) {
		return nil, "", inputErrorf("local-pdf #%d: missing %%PDF- magic header", index)
	}
	return raw, sha256Hex(raw), nil
}

// ToolOutput captures bounded stdout/stderr and exit status from sandboxed Poppler tools.
type ToolOutput struct {
	Stdout   []byte
	Stderr   []byte
	ExitCode int
}

// toolBuffer enforces a strict byte cap without embedding bytes.Buffer (whose
// promoted ReadFrom would bypass Write's cap).
type toolBuffer struct {
	data  bytes.Buffer
	limit int
}

func (b *toolBuffer) Write(p []byte) (int, error) {
	limit := b.limit
	if limit <= 0 {
		limit = MaxToolOutputBytes
	}
	if b.data.Len()+len(p) > limit {
		return 0, errors.New("poppler tool output exceeded byte cap")
	}
	return b.data.Write(p)
}

// PopplerExtractor runs pdfinfo and pdftotext inside a bubblewrap sandbox
// mounted only with a private 0700 temp directory containing anonymous input.pdf.
type PopplerExtractor struct {
	LookPath       func(string) (string, error)
	Run            func(ctx context.Context, dir string, argv []string) (ToolOutput, error)
	MaxOutputBytes int
	PerPageTimeout time.Duration
	PerPDFTimeout  time.Duration
}

var (
	pdfInfoPagesRe  = regexp.MustCompile(`(?m)^Pages:[ \t]+([0-9]+)[ \t]*$`)
	pdfInfoTitleRe  = regexp.MustCompile(`(?m)^Title:[ \t]+(.+)$`)
	pdfInfoAuthorRe = regexp.MustCompile(`(?m)^Author:[ \t]+(.+)$`)
)

func (e *PopplerExtractor) preflight() error {
	if e.Run != nil {
		return nil
	}
	lookup := e.LookPath
	if lookup == nil {
		lookup = exec.LookPath
	}
	for _, bin := range []string{"bwrap", "pdfinfo", "pdftotext"} {
		if path, err := lookup(bin); err != nil || path == "" {
			return fmt.Errorf("missing required PDF sandbox tool %q", bin)
		}
	}
	return nil
}

// BuildBwrapArgv builds the exact isolated bubblewrap argv for Poppler commands.
func BuildBwrapArgv(tmpDir string, command ...string) []string {
	argv := []string{
		"bwrap",
		"--unshare-net",
		"--unshare-pid",
		"--unshare-ipc",
		"--unshare-uts",
		"--new-session",
		"--die-with-parent",
		"--tmpfs", "/",
		"--ro-bind", "/usr", "/usr",
	}
	for _, name := range []string{"/bin", "/lib", "/lib64", "/etc/ld.so.cache", "/etc/fonts", "/var/cache/fontconfig"} {
		argv = append(argv, "--ro-bind-try", name, name)
	}
	argv = append(argv,
		"--dev", "/dev",
		"--proc", "/proc",
		"--tmpfs", "/tmp",
		"--ro-bind", tmpDir, "/work",
		"--clearenv",
		"--setenv", "LC_ALL", "C.UTF-8",
		"--setenv", "HOME", "/tmp",
		"--setenv", "PATH", "/usr/bin:/bin",
		"--chdir", "/work",
		"--",
	)
	argv = append(argv, command...)
	return argv
}

func (e *PopplerExtractor) runSandboxed(ctx context.Context, tmpDir string, timeout time.Duration, command ...string) (ToolOutput, error) {
	argv := BuildBwrapArgv(tmpDir, command...)
	runCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	if e.Run != nil {
		out, err := e.Run(runCtx, tmpDir, argv)
		if err != nil {
			return ToolOutput{}, errors.New("sandboxed poppler execution failed")
		}
		limit := e.MaxOutputBytes
		if limit <= 0 {
			limit = MaxToolOutputBytes
		}
		if len(out.Stdout) > limit || len(out.Stderr) > limit {
			return ToolOutput{}, errors.New("poppler tool output exceeded byte cap")
		}
		if out.ExitCode != 0 || bytes.HasPrefix(out.Stderr, []byte("bwrap:")) {
			return ToolOutput{}, fmt.Errorf("sandboxed poppler failed (exit %d)", out.ExitCode)
		}
		return out, nil
	}

	cmd := exec.CommandContext(runCtx, argv[0], argv[1:]...)
	cmd.Dir = tmpDir
	cmd.Env = []string{"PATH=/usr/bin:/bin", "LC_ALL=C.UTF-8"}
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error {
		if cmd.Process != nil {
			return syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
		}
		return nil
	}
	cmd.WaitDelay = 2 * time.Second

	limit := e.MaxOutputBytes
	if limit <= 0 {
		limit = MaxToolOutputBytes
	}
	stdout := toolBuffer{limit: limit}
	stderr := toolBuffer{limit: limit}
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr

	err := cmd.Run()
	if runCtx.Err() != nil {
		return ToolOutput{}, fmt.Errorf("sandboxed poppler timed out: %w", runCtx.Err())
	}
	var exitErr *exec.ExitError
	if err != nil && !errors.As(err, &exitErr) {
		return ToolOutput{}, errors.New("sandboxed poppler execution failed or exceeded output cap")
	}
	code := 0
	if cmd.ProcessState != nil {
		code = cmd.ProcessState.ExitCode()
	}
	out := ToolOutput{
		Stdout:   stdout.data.Bytes(),
		Stderr:   stderr.data.Bytes(),
		ExitCode: code,
	}
	if out.ExitCode != 0 || bytes.HasPrefix(out.Stderr, []byte("bwrap:")) {
		return ToolOutput{}, fmt.Errorf("sandboxed poppler failed (exit %d)", out.ExitCode)
	}
	return out, nil
}

// ExtractPages copies verified PDF bytes to an anonymous 0600 input.pdf inside a
// private 0700 temp directory, queries total physical pages with pdfinfo, and
// extracts text for pages 1..min(totalPages, maxScanPages) via pdftotext in bwrap.
func (e *PopplerExtractor) ExtractPages(ctx context.Context, pdfBytes []byte, maxScanPages int) (int, []RawPage, error) {
	return e.extractPages(ctx, pdfBytes, maxScanPages, nil)
}

// Metadata is taken from the same anonymous byte snapshot as the pages. Never
// substitute a local filename or a PDF creation date for bibliographic data.
func (e *PopplerExtractor) extractPages(ctx context.Context, pdfBytes []byte, maxScanPages int, metadata *Candidate) (int, []RawPage, error) {
	if len(pdfBytes) == 0 || !bytes.HasPrefix(pdfBytes, []byte("%PDF-")) {
		return 0, nil, errors.New("invalid PDF input bytes")
	}
	if err := e.preflight(); err != nil {
		return 0, nil, err
	}
	if maxScanPages <= 0 || maxScanPages > MaxScanPages {
		maxScanPages = MaxScanPages
	}
	perPageTimeout := e.PerPageTimeout
	if perPageTimeout <= 0 {
		perPageTimeout = PerPageExtractTimeout
	}
	perPDFTimeout := e.PerPDFTimeout
	if perPDFTimeout <= 0 {
		perPDFTimeout = PerPDFExtractTimeout
	}

	pdfCtx, cancelPDF := context.WithTimeout(ctx, perPDFTimeout)
	defer cancelPDF()

	tmpDir, err := os.MkdirTemp("", "ar-intake-pdf-*")
	if err != nil {
		return 0, nil, errors.New("cannot create private temporary extraction directory")
	}
	defer os.RemoveAll(tmpDir)
	if err := os.Chmod(tmpDir, 0700); err != nil {
		return 0, nil, errors.New("cannot secure private temporary extraction directory")
	}

	inputPath := filepath.Join(tmpDir, "input.pdf")
	f, err := os.OpenFile(inputPath, os.O_WRONLY|os.O_CREATE|os.O_EXCL|syscall.O_NOFOLLOW, 0600)
	if err != nil {
		return 0, nil, errors.New("cannot stage anonymous PDF input")
	}
	if _, err := f.Write(pdfBytes); errors.Join(err, f.Close()) != nil {
		return 0, nil, errors.New("cannot write anonymous PDF input")
	}

	infoOut, err := e.runSandboxed(pdfCtx, tmpDir, perPageTimeout, "pdfinfo", "/work/input.pdf")
	if err != nil {
		return 0, nil, fmt.Errorf("pdfinfo failed: %w", err)
	}
	counts := pdfInfoPagesRe.FindAllSubmatch(infoOut.Stdout, 2)
	if len(counts) != 1 {
		return 0, nil, errors.New("pdfinfo output missing or ambiguous Pages count")
	}
	if metadata != nil {
		if title := pdfInfoTitleRe.FindSubmatch(infoOut.Stdout); metadata.Title == "" && title != nil {
			metadata.Title = strings.TrimSpace(string(title[1]))
		}
		if author := pdfInfoAuthorRe.FindSubmatch(infoOut.Stdout); len(metadata.Authors) == 0 && author != nil {
			metadata.Authors = []string{strings.TrimSpace(string(author[1]))}
		}
	}
	totalPages, err := strconv.Atoi(string(counts[0][1]))
	if err != nil || totalPages < 1 {
		return 0, nil, errors.New("pdfinfo reported invalid page count")
	}

	scanLimit := min(totalPages, maxScanPages)
	pages := make([]RawPage, 0, scanLimit)
	remaining := MaxToolOutputBytes
	for p := 1; p <= scanLimit; p++ {
		if err := pdfCtx.Err(); err != nil {
			return 0, nil, fmt.Errorf("PDF extraction timed out at page %d: %w", p, err)
		}
		pStr := strconv.Itoa(p)
		out, err := e.runSandboxed(pdfCtx, tmpDir, perPageTimeout, "pdftotext", "-f", pStr, "-l", pStr, "-nopgbrk", "/work/input.pdf", "-")
		if err != nil {
			return 0, nil, fmt.Errorf("pdftotext failed on page %d: %w", p, err)
		}
		remaining -= len(out.Stdout)
		if remaining < 0 {
			return 0, nil, errors.New("PDF text exceeds aggregate output cap")
		}
		pages = append(pages, RawPage{
			PhysicalPage: p,
			Text:         string(out.Stdout),
		})
	}
	return totalPages, pages, nil
}
