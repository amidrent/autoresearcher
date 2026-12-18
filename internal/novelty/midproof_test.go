package novelty

import (
	"context"
	"errors"
	"fmt"
	"io"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"
	"unicode/utf8"
)

func midproofTrust(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	if err := os.Chmod(dir, 0700); err != nil {
		t.Fatal(err)
	}
	return dir
}

func midproofKeys(t *testing.T) RegistryCredentials {
	t.Helper()
	file := writeTest(t, "credentials.env", "OPENALEX_API_KEY=fixture-alex\nGITHUB_READONLY_TOKEN=fixture-code\nSEMANTIC_SCHOLAR_API_KEY=fixture-other\n", 0600)
	creds, err := LoadRegistryCredentials(file)
	if err != nil {
		t.Fatal(err)
	}
	return creds
}

func midproofResponse(status int, body string) *http.Response {
	return &http.Response{StatusCode: status, Header: http.Header{"Content-Type": {"application/json"}}, Body: io.NopCloser(strings.NewReader(body))}
}

const midproofGitHubPage = `{"total_count":1000,"incomplete_results":false,"items":[
	{"html_url":"https://github.com/google-deepmind/formal-conjectures/blob/abc/Foo.lean?unused=1","path":"Foo.lean","text_matches":[{"fragment":"lemma add_comm"}]},
	{"html_url":"https://github.com/google-deepmind/formal-conjectures/blob/def/Bar.lean","name":"Bar.lean"}]}`

func TestMidproofOnePage(t *testing.T) {
	t.Parallel()
	const term = "public mathematics"
	const blob = "https://github.com/google-deepmind/formal-conjectures/blob/abc/Foo.lean"
	for _, tc := range []struct {
		source, endpoint, param, query, body, id, snippet string
	}{
		{"openalex_works", "api.openalex.org/works", "search", term,
			`{"meta":{"count":501,"next_cursor":"more"},"results":[{"id":"https://openalex.org/W42","title":null,"display_name":"First work","doi":"https://doi.org/10.1234/WORK","abstract_inverted_index":{"abstract":[3],"A":[0],"short":[1]}},{"id":"W102","title":"Ignored"}]}`,
			"doi:10.1234/work", "A short abstract"},
		{"github_code", "api.github.com/search/code", "q", term, midproofGitHubPage, blob, "lemma add_comm"},
		{"formal_conjectures", "api.github.com/search/code", "q", term + " repo:google-deepmind/formal-conjectures", midproofGitHubPage, blob, "lemma add_comm"},
		{"arxiv_api", "export.arxiv.org/api/query", "search_query", `all:"public mathematics"`,
			`<feed xmlns="http://www.w3.org/2005/Atom"><entry><id>http://arxiv.org/abs/2401.00001v2</id><title>First</title><summary>x &amp; y</summary></entry></feed>`,
			"arxiv:2401.00001v2", "x & y"},
		{"loogle_mathlib4", "loogle.lean-lang.org/json", "q", term,
			`{"hits":[{"module":"Mathlib.Data.Nat.Basic","name":"Nat.add_comm","type":"∀ n m : ℕ, n + m = m + n"},{"name":"ignored"}]}`,
			"https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Basic.html#Nat.add_comm", "∀ n m : ℕ, n + m = m + n"},
	} {
		t.Run(tc.source, func(t *testing.T) {
			calls := 0
			client := MidproofClient{TrustDir: midproofTrust(t), Credentials: midproofKeys(t)}
			client.Transport = providerRT(func(r *http.Request) (*http.Response, error) {
				calls++
				params := r.URL.Query()
				if r.Method != "GET" || r.URL.Scheme != "https" || r.URL.Host+r.URL.Path != tc.endpoint || params.Get(tc.param) != tc.query || params.Has("cursor") || params.Has("page") {
					t.Fatal("unexpected target, method or search scope")
				}
				github := r.URL.Host == "api.github.com"
				if github != (r.Header.Get("Authorization") == "Bearer fixture-code") || (!github && r.Header.Get("Authorization") != "") || r.Header.Get("x-api-key") != "" {
					t.Fatal("credential routed to wrong host")
				}
				if (tc.source == "openalex_works") != (params.Get("api_key") == "fixture-alex") {
					t.Fatal("incorrect OpenAlex key routing")
				}
				if github && (params.Get("per_page") != "1" || !strings.Contains(r.Header.Get("Accept"), "text-match")) || tc.source == "openalex_works" && params.Get("per-page") != "1" || tc.source == "arxiv_api" && params.Get("max_results") != "1" {
					t.Fatal("top-k not requested")
				}
				return midproofResponse(200, tc.body), nil
			})
			page, err := client.Lookup(t.Context(), tc.source, term, 1)
			if err != nil || calls != 1 || len(page.Hits) != 1 || !page.SecretRedactionChecked || page.Source != tc.source {
				t.Fatalf("lookup: %v, calls=%d hits=%d", err, calls, len(page.Hits))
			}
			h := page.Hits[0]
			if h.CanonicalID != tc.id || h.Snippet != tc.snippet || h.CitationKey == "" || h.Title == "" || !strings.HasPrefix(h.URL, "https://") {
				t.Fatal("incorrect normalized hit", h)
			}
		})
	}
}

func TestMidproofRejectBeforeIO(t *testing.T) {
	t.Parallel()
	c := MidproofClient{TrustDir: midproofTrust(t), Transport: providerRT(func(*http.Request) (*http.Response, error) {
		t.Fatal("unapproved request")
		return nil, nil
	})}
	for _, source := range []string{"openalex_works", "github_code", "formal_conjectures", "semantic_scholar", "https://example.invalid"} {
		if _, err := c.Lookup(t.Context(), source, "Nat", 5); err == nil {
			t.Fatal(source)
		}
	}
	c.Credentials = midproofKeys(t)
	for _, tc := range []struct {
		q string
		k int
	}{{"", 1}, {"  ", 1}, {"a\nb", 1}, {strings.Repeat("n", 513), 5}, {"Nat", 0}, {"Nat", 16}, {"repo:elsewhere/project", 1}, {"Nat OR Int", 1}, {`fixture%252Dother`, 1}} {
		if _, err := c.Lookup(t.Context(), "formal_conjectures", tc.q, tc.k); err == nil {
			t.Fatal("invalid request accepted")
		}
	}
	if _, err := os.Stat(filepath.Join(c.TrustDir, "rate_state")); !os.IsNotExist(err) {
		t.Fatal("invalid request changed rate state")
	}
}

func TestMidproofRedactionAndByteBounds(t *testing.T) {
	t.Parallel()
	creds := midproofKeys(t)
	text := strings.Repeat("λ", 1023) + "🌐"
	body := fmt.Sprintf(`{"meta":{"count":2000},"results":[
		{"id":"W1","title":"fixtur\u0065-other","abstract":"%sfixture-code"},
		{"id":"W2","title":"Safe","abstract":"%s"},
		{"id":"W3","title":"Third","abstract_inverted_index":{"fixture%%252Dalex":[0]}}]}`, strings.Repeat("x", 2044), text)
	c := MidproofClient{TrustDir: midproofTrust(t), Credentials: creds, Transport: providerRT(func(*http.Request) (*http.Response, error) {
		return midproofResponse(200, body), nil
	})}
	page, err := c.Lookup(t.Context(), "openalex_works", "math", 15)
	if err != nil || len(page.Hits) != 3 || !page.SecretRedactionChecked {
		t.Fatal("redaction failed", err)
	}
	h := page.Hits
	if h[0].Title != "[redacted]" || h[0].Snippet != "[redacted]" || h[2].Snippet != "[redacted]" || len(h[1].Snippet) != 2046 || !utf8.ValidString(h[1].Snippet) {
		t.Fatal("unredacted, unbounded or split UTF-8")
	}
	if data, err := Canonical(page); err != nil || creds.ContainsSecret(string(data)) {
		t.Fatal("credential echo in returned page")
	}
}

func TestMidproofRejectUnsafeResponses(t *testing.T) {
	t.Parallel()
	creds := midproofKeys(t)
	for _, tc := range []struct {
		source string
		status int
		body   string
	}{
		{"loogle_mathlib4", 200, `{"hits":[],"hits":[]}`},
		{"loogle_mathlib4", 200, `{"hits":[],"error":"bad query"}`},
		{"loogle_mathlib4", 200, `{"hits":[]}` + strings.Repeat(" ", wireLimit)},
		{"arxiv_api", 200, `<feed xmlns="http://www.w3.org/2005/Atom"><entry><id>https://example.invalid/abs/2001.0001</id></entry></feed>`},
		{"formal_conjectures", 200, strings.Replace(midproofGitHubPage, formalRepo, "other/project", 1)},
		{"github_code", 200, strings.Replace(midproofGitHubPage, "github.com", "github.com.invalid", 1)},
		{"github_code", 200, strings.Replace(midproofGitHubPage, "Foo.lean", "fixture-alex", 1)},
		{"github_code", 200, strings.Replace(midproofGitHubPage, "false", "true", 1)},
		{"openalex_works", 200, `{"meta":{"count":1},"results":[{"id":"W1","title":"Title","abstract_inverted_index":{"A":[0],"B":[0]}}]}`},
		{"openalex_works", 200, `{"meta":{"count":1},"results":[{"id":"W1","title":"Title","abstract_inverted_index":{"A":[999999999]}}]}`},
		{"openalex_works", 302, ""}, {"openalex_works", 429, "fixture-alex"}, {"openalex_works", 0, ""},
	} {
		calls := 0
		c := MidproofClient{TrustDir: midproofTrust(t), Credentials: creds, Transport: providerRT(func(req *http.Request) (*http.Response, error) {
			calls++
			if tc.status == 0 {
				return nil, errors.New(req.URL.String())
			}
			res := midproofResponse(tc.status, tc.body)
			res.Header.Set("Location", "https://example.invalid/fixture-other")
			return res, nil
		})}
		page, err := c.Lookup(t.Context(), tc.source, "Nat", 1)
		if err == nil || calls != 1 || creds.ContainsSecret(err.Error()) || len(page.Hits) != 0 {
			t.Fatalf("unsafe response accepted or leaked from %s (%d)", tc.source, tc.status)
		}
		if len(tc.body) > wireLimit && !errors.Is(err, errBodyLimit) {
			t.Fatal("response cap missing")
		}
	}
}

func TestMidproofPacing(t *testing.T) {
	t.Parallel()
	for source, minimum := range map[string]time.Duration{"github_code": 6 * time.Second, "formal_conjectures": 6 * time.Second, "arxiv_api": 3 * time.Second, "openalex_works": 150 * time.Millisecond, "semantic_scholar": time.Second} {
		if _, pace := registryPace(source); pace < minimum {
			t.Fatal("insufficient pacing", source)
		}
	}
	trust := midproofTrust(t)
	calls := 0
	first := MidproofClient{TrustDir: trust, Credentials: midproofKeys(t), Transport: providerRT(func(*http.Request) (*http.Response, error) {
		calls++
		res := midproofResponse(429, "")
		res.Header.Set("Retry-After", "120")
		return res, nil
	})}
	if _, err := first.Lookup(t.Context(), "github_code", "graph", 1); !errors.Is(err, errHTTP) {
		t.Fatal(err)
	}
	file := filepath.Join(trust, "rate_state", "github_code.lock")
	stamp, err := os.ReadFile(file)
	if err != nil || string(stamp) < fmt.Sprint(time.Now().Add(110*time.Second).UnixNano()) {
		t.Fatal("retry-after not durable", err)
	}
	second := MidproofClient{TrustDir: trust, Credentials: first.Credentials, Transport: first.Transport}
	ctx, cancel := context.WithTimeout(t.Context(), 50*time.Millisecond)
	defer cancel()
	if _, err := second.Lookup(ctx, "formal_conjectures", "graph", 1); !errors.Is(err, context.DeadlineExceeded) || calls != 1 {
		t.Fatal("a second client bypassed GitHub cooldown", err)
	}
}

func TestMidproofCapsPersistedCooldown(t *testing.T) {
	t.Parallel()
	for _, h := range []http.Header{
		{"Retry-After": {"4294967295"}},
		{"Retry-After": {"Fri, 31 Dec 9999 23:59:59 GMT"}},
		{"X-Ratelimit-Remaining": {"0"}, "X-Ratelimit-Reset": {"4294967295"}},
	} {
		c := MidproofClient{TrustDir: midproofTrust(t), Transport: providerRT(func(*http.Request) (*http.Response, error) {
			return &http.Response{StatusCode: 429, Header: h, Body: http.NoBody}, nil
		})}
		before := time.Now()
		if _, err := c.Lookup(t.Context(), "arxiv_api", "graph", 1); !errors.Is(err, errHTTP) {
			t.Errorf("unexpected cooldown error for %v: %v", h, err)
		}
		stamp, err := os.ReadFile(filepath.Join(c.TrustDir, "rate_state", "arxiv_api.lock"))
		if err != nil || string(stamp) < fmt.Sprint(before.Add(time.Hour).UnixNano()) || string(stamp) > fmt.Sprint(time.Now().Add(time.Hour).UnixNano()) {
			t.Errorf("expected one-hour cooldown for %v, got %q (%v)", h, stamp, err)
		}
	}
}

func TestMidproofCrossProcessLock(t *testing.T) {
	if trust := os.Getenv("AR_TEST_MIDPROOF_RATE_DIR"); trust != "" {
		c := MidproofClient{TrustDir: trust, Transport: providerRT(func(*http.Request) (*http.Response, error) {
			t.Fatal("child dispatched through parent lock")
			return nil, nil
		})}
		ctx, cancel := context.WithTimeout(t.Context(), 50*time.Millisecond)
		defer cancel()
		if _, err := c.Lookup(ctx, "arxiv_api", "graph", 1); !errors.Is(err, context.DeadlineExceeded) {
			t.Fatal(err)
		}
		return
	}
	trust := midproofTrust(t)
	f, err := rateFile(trust, "arxiv_api.lock")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	if err := syscall.Flock(int(f.Fd()), syscall.LOCK_EX); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestMidproofCrossProcessLock$")
	cmd.Env = append(os.Environ(), "AR_TEST_MIDPROOF_RATE_DIR="+trust)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("child: %v %s", err, out)
	}
}

func TestMidproofRateStateRejectsAliasesAndCorruption(t *testing.T) {
	t.Parallel()
	for _, kind := range []string{"symlink", "hardlink", "dirlink", "corrupt"} {
		trust, other := midproofTrust(t), t.TempDir()
		dir := filepath.Join(trust, "rate_state")
		file, target := filepath.Join(dir, "arxiv_api.lock"), filepath.Join(other, "outside")
		if err := os.WriteFile(target, nil, 0600); err != nil {
			t.Fatal(err)
		}
		if kind != "dirlink" {
			if err := os.Mkdir(dir, 0700); err != nil {
				t.Fatal(err)
			}
		}
		var err error
		switch kind {
		case "dirlink":
			err = os.Symlink(other, dir)
		case "symlink":
			err = os.Symlink(target, file)
		case "hardlink":
			err = os.Link(target, file)
		case "corrupt":
			err = os.WriteFile(file, []byte("partial"), 0600)
		}
		if err != nil {
			t.Fatal(err)
		}
		c := MidproofClient{TrustDir: trust, Transport: providerRT(func(*http.Request) (*http.Response, error) {
			t.Fatal("unsafe rate state dispatched")
			return nil, nil
		})}
		if _, err := c.Lookup(t.Context(), "arxiv_api", "math", 2); !errors.Is(err, errRateState) {
			t.Fatal(kind, err)
		}
	}
}
