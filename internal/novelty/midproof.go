package novelty

import (
	"context"
	"encoding/xml"
	"errors"
	"io"
	"mime"
	"net/http"
	"net/url"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"syscall"
	"time"
	"unicode"
	"unicode/utf8"
)

const (
	formalRepo = "google-deepmind/formal-conjectures"
	maxSnippet = 2 << 10
)

// MidproofClient fetches references, not clearance evidence. It must never
// expand a search by language, repository, cursor, or a link in a response.
type MidproofClient struct {
	TrustDir    string
	Credentials RegistryCredentials
	Transport   http.RoundTripper
	// Recheck turn authority after waiting for the host-wide rate slot.
	BeforeDispatch func() error
}

type MidproofHit struct {
	CitationKey string `json:"citation_key"`
	CanonicalID string `json:"canonical_id"`
	URL         string `json:"url"`
	Title       string `json:"title"`
	Snippet     string `json:"snippet"`
}

type MidproofPage struct {
	Source                 string        `json:"source"`
	Hits                   []MidproofHit `json:"hits"`
	SecretRedactionChecked bool          `json:"secret_redaction_checked"`
}

// PublicMathType shares the Stage 2 closed Mathlib vocabulary, not its
// red-team disclosure policy or its source coverage requirements.
func PublicMathType(s string) bool { return validType(s) }

func (c MidproofClient) Validate(source, query string, topK int) error {
	if topK < 1 || topK > 15 || strings.TrimSpace(query) == "" || len(query) > 512 || !utf8.ValidString(query) ||
		strings.IndexFunc(query, unicode.IsControl) >= 0 || c.Credentials.ContainsSecret(query) {
		return errors.New("invalid mid-proof query or top-k")
	}
	switch source {
	case "loogle_mathlib4", "arxiv_api":
		return nil
	case "openalex_works":
		if c.Credentials.OpenAlexKey() != "" {
			return nil
		}
	case "github_code", "formal_conjectures":
		// Repository qualifiers are controller-owned. No user-supplied
		// scope, quoted escape, or disjunction may widen the fixed search.
		if strings.ContainsAny(query, `:"\`) || githubOr.MatchString(query) {
			return errors.New("invalid GitHub search terms")
		}
		if c.Credentials.snapshot.values[githubEnv] != "" {
			return nil
		}
	default:
		return errors.New("mid-proof source not allowed")
	}
	return errors.New("required registry key missing from --credentials-env")
}

var githubOr = regexp.MustCompile(`(?i)\bor\b`)

func (c MidproofClient) request(ctx context.Context, source, query string, k int) (*http.Request, error) {
	if err := c.Validate(source, query, k); err != nil {
		return nil, err
	}
	var endpoint string
	n := strconv.Itoa(k)
	params, headers := url.Values{}, http.Header{}
	headers.Set("User-Agent", "Autoresearcher (+https://github.com/amidrent/autoresearcher)")
	switch source {
	case "loogle_mathlib4":
		endpoint = "https://loogle.lean-lang.org/json"
		params.Set("q", query)
	case "arxiv_api":
		endpoint = "https://export.arxiv.org/api/query"
		params.Set("search_query", "all:"+phrase(query))
		params.Set("max_results", n)
	case "openalex_works":
		endpoint = worksEndpoint
		params.Set("search", query)
		params.Set("select", openAlexSelectFields+",doi,abstract_inverted_index")
		params.Set("per-page", n)
		params.Set("api_key", c.Credentials.OpenAlexKey())
	case "github_code", "formal_conjectures":
		endpoint = "https://api.github.com/search/code"
		if source == "formal_conjectures" {
			query += " repo:" + formalRepo
		}
		params.Set("q", query)
		params.Set("per_page", n)
		headers.Set("Accept", "application/vnd.github.text-match+json")
		headers.Set("Authorization", "Bearer "+c.Credentials.snapshot.values[githubEnv])
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, endpoint, nil)
	if err != nil {
		return nil, errWire
	}
	req.URL.RawQuery, req.Header = params.Encode(), headers
	return req, nil
}

// Code search has a separate 10 requests/minute limit. Both GitHub names
// share a bucket. Semantic Scholar has a pace, but is NOT a lookup source.
func registryPace(source string) (string, time.Duration) {
	switch source {
	case "github_code", "formal_conjectures":
		return "github_code", 6100 * time.Millisecond
	case "arxiv_api":
		return source, 3 * time.Second
	case "openalex_works":
		return source, 150 * time.Millisecond
	case "semantic_scholar":
		return source, 1150 * time.Millisecond
	case "loogle_mathlib4":
		return source, time.Second
	}
	return "", 0
}

var errRateState = errors.New("unsafe or invalid registry rate state")

func rateFile(trust, name string) (*os.File, error) {
	if !filepath.IsAbs(trust) || filepath.Clean(trust) != trust || !external(trust) {
		return nil, errRateState
	}
	const flags = syscall.O_DIRECTORY | syscall.O_NOFOLLOW
	root, err := os.OpenFile(trust, flags, 0)
	if err != nil {
		return nil, errRateState
	}
	defer root.Close()
	st, err := root.Stat()
	if err != nil || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) || st.Mode().Perm()&022 != 0 {
		return nil, errRateState
	}
	if err := syscall.Mkdirat(int(root.Fd()), "rate_state", 0700); err != nil && !errors.Is(err, os.ErrExist) {
		return nil, errRateState
	}
	fd, err := syscall.Openat(int(root.Fd()), "rate_state", flags|syscall.O_CLOEXEC, 0)
	if err != nil {
		return nil, errRateState
	}
	dir := os.NewFile(uintptr(fd), filepath.Join(trust, "rate_state"))
	defer dir.Close()
	st, err = dir.Stat()
	if err != nil || st.Mode() != os.ModeDir|0700 || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) || root.Sync() != nil {
		return nil, errRateState
	}
	fd, err = syscall.Openat(int(dir.Fd()), name, syscall.O_RDWR|syscall.O_CREAT|syscall.O_CLOEXEC|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0600)
	if err != nil {
		return nil, errRateState
	}
	f := os.NewFile(uintptr(fd), filepath.Join(dir.Name(), name))
	if dir.Sync() != nil || !validRateFile(f) {
		f.Close()
		return nil, errRateState
	}
	return f, nil
}

func validRateFile(f *os.File) bool {
	st, err := f.Stat()
	cur, statErr := os.Lstat(f.Name())
	resolved, pathErr := filepath.EvalSymlinks(f.Name())
	return err == nil && statErr == nil && pathErr == nil && resolved == f.Name() && os.SameFile(st, cur) && st.Mode() == 0600 &&
		st.Sys().(*syscall.Stat_t).Nlink == 1 && st.Sys().(*syscall.Stat_t).Uid == uint32(os.Geteuid())
}

func waitRate(ctx context.Context, f *os.File) error {
	for {
		err := syscall.Flock(int(f.Fd()), syscall.LOCK_EX|syscall.LOCK_NB)
		if err == nil {
			break
		}
		if err != syscall.EWOULDBLOCK && err != syscall.EINTR {
			return errRateState
		}
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-time.After(10 * time.Millisecond):
		}
	}
	data, err := io.ReadAll(io.LimitReader(f, 21))
	if err != nil || !validRateFile(f) {
		return errRateState
	}
	if len(data) == 0 {
		return ctx.Err()
	}
	ns, err := strconv.ParseInt(string(data), 10, 64)
	if err != nil || len(data) != 19 || ns <= 0 {
		return errRateState
	}
	if delay := time.Until(time.Unix(0, ns)); delay > 0 {
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-time.After(delay):
		}
	}
	return ctx.Err()
}

// The lock and fixed-size timestamp share a permanent inode. Never rename,
// truncate or unlink it while another controller may already be waiting.
func saveRate(f *os.File, next time.Time) error {
	stamp := strconv.FormatInt(next.UnixNano(), 10)
	if len(stamp) != 19 || !validRateFile(f) {
		return errRateState
	}
	if _, err := f.WriteAt([]byte(stamp), 0); err != nil || f.Sync() != nil {
		return errRateState
	}
	return nil
}

func retryAfter(h http.Header) time.Time {
	now := time.Now()
	value := h.Get("Retry-After")
	until, _ := http.ParseTime(value)
	if secs, err := strconv.ParseUint(value, 10, 32); err == nil {
		until = now.Add(time.Duration(secs) * time.Second)
	}
	if h.Get("X-RateLimit-Remaining") == "0" {
		if reset, err := strconv.ParseUint(h.Get("X-RateLimit-Reset"), 10, 32); err == nil && time.Unix(int64(reset), 0).After(until) {
			until = time.Unix(int64(reset), 0)
		}
	}
	// Bound untrusted dates before converting to UnixNano on the shared inode.
	if ceiling := now.Add(time.Hour); until.After(ceiling) {
		return ceiling
	}
	return until
}

func (c MidproofClient) fetch(req *http.Request, source string) ([]byte, error) {
	bucket, pace := registryPace(source)
	f, err := rateFile(c.TrustDir, bucket+".lock")
	if err != nil {
		return nil, err
	}
	defer f.Close()
	if err := waitRate(req.Context(), f); err != nil {
		return nil, err
	}
	if c.BeforeDispatch != nil {
		if err := c.BeforeDispatch(); err != nil {
			return nil, err
		}
	}
	next := time.Now().Add(pace)
	if err := saveRate(f, next); err != nil {
		return nil, err
	}
	if err := req.Context().Err(); err != nil {
		return nil, err
	}
	client := http.Client{Transport: c.Transport, CheckRedirect: denyRedirect, Timeout: 30 * time.Second}
	res, err := client.Do(req)
	if err != nil {
		if res != nil && res.Body != nil {
			res.Body.Close()
		}
		// Do not propagate net/http's URL-bearing errors (OpenAlex key).
		return nil, errors.New("mid-proof request failed")
	}
	defer res.Body.Close()
	if until := retryAfter(res.Header); until.After(next) {
		if err := saveRate(f, until); err != nil {
			return nil, err
		}
	}
	if res.StatusCode != http.StatusOK {
		return nil, errHTTP
	}
	media, _, _ := mime.ParseMediaType(res.Header.Get("Content-Type"))
	if source != "arxiv_api" && media != "application/json" {
		return nil, errWire
	}
	raw, err := io.ReadAll(io.LimitReader(res.Body, wireLimit+1))
	if err != nil {
		return nil, errWire
	}
	if len(raw) > wireLimit {
		return nil, errBodyLimit
	}
	return raw, nil
}

func (c MidproofClient) Lookup(ctx context.Context, source, query string, topK int) (MidproofPage, error) {
	if err := ctx.Err(); err != nil {
		return MidproofPage{}, err
	}
	ctx, cancel := context.WithTimeout(ctx, 45*time.Second)
	defer cancel()
	req, err := c.request(ctx, source, query, topK)
	if err != nil {
		return MidproofPage{}, err
	}
	raw, err := c.fetch(req, source)
	if err != nil {
		return MidproofPage{}, err
	}
	var hits []MidproofHit
	switch source {
	case "loogle_mathlib4":
		hits, err = loogleHits(raw, topK)
	case "arxiv_api":
		hits, err = arxivHits(raw, topK)
	case "openalex_works":
		hits, err = c.openAlexHits(raw, topK)
	case "github_code", "formal_conjectures":
		hits, err = githubHits(raw, topK, source == "formal_conjectures")
	}
	if err != nil {
		return MidproofPage{}, err
	}
	for i := range hits {
		h := &hits[i]
		h.Title, h.Snippet = c.text(h.Title), c.text(h.Snippet)
		if h.Title == "" || len(h.URL) > maxSnippet || len(h.CanonicalID) > maxSnippet ||
			c.Credentials.ContainsSecret(h.URL) || c.Credentials.ContainsSecret(h.CanonicalID) {
			return MidproofPage{}, errWire
		}
		h.CitationKey = "mp" + sha([]byte(h.CanonicalID))[:16]
	}
	page := MidproofPage{Source: source, Hits: hits, SecretRedactionChecked: true}
	data, err := Canonical(page)
	if err != nil || c.Credentials.ContainsSecret(string(data)) {
		return MidproofPage{}, errWire
	}
	return page, ctx.Err()
}

// Check before truncation (a key may straddle the cut) and after decoding
// provider-specific formats, including XML entities and inverted abstracts.
func (c MidproofClient) text(s string) string {
	if c.Credentials.ContainsSecret(s) {
		return "[redacted]"
	}
	s = strings.Join(strings.FieldsFunc(s, func(r rune) bool {
		return unicode.IsSpace(r) || unicode.IsControl(r) || unicode.Is(unicode.Cf, r)
	}), " ")
	if c.Credentials.ContainsSecret(s) {
		return "[redacted]"
	}
	if len(s) > maxSnippet {
		s = s[:maxSnippet]
		for !utf8.ValidString(s) {
			s = s[:len(s)-1]
		}
	}
	return s
}

func loogleHits(raw []byte, k int) ([]MidproofHit, error) {
	var p struct {
		Error string `json:"error"`
		Hits  []struct {
			Name   string `json:"name"`
			Module string `json:"module"`
			Type   string `json:"type"`
		} `json:"hits"`
	}
	if wireJSON(raw, &p) != nil || p.Error != "" || p.Hits == nil {
		return nil, errWire
	}
	var out []MidproofHit
	for _, h := range p.Hits[:min(k, len(p.Hits))] {
		if !declPattern.MatchString(h.Module) || strings.TrimSpace(h.Name) == "" {
			return nil, errWire
		}
		link := "https://leanprover-community.github.io/mathlib4_docs/" + strings.ReplaceAll(h.Module, ".", "/") + ".html#" + url.PathEscape(h.Name)
		out = append(out, MidproofHit{Title: h.Name, Snippet: h.Type, CanonicalID: link, URL: link})
	}
	return out, nil
}

var atomID = regexp.MustCompile(`^https?://arxiv\.org/abs/([0-9]{4}\.[0-9]{4,5}|[a-zA-Z][a-zA-Z0-9.\-]*/[0-9]{7})(v[1-9][0-9]*)?$`)

func arxivHits(raw []byte, k int) ([]MidproofHit, error) {
	var feed struct {
		XMLName xml.Name `xml:"http://www.w3.org/2005/Atom feed"`
		Entries []struct {
			ID      string `xml:"id"`
			Title   string `xml:"title"`
			Summary string `xml:"summary"`
		} `xml:"entry"`
	}
	if xmlDoc(raw, &feed) != nil {
		return nil, errWire
	}
	var out []MidproofHit
	for _, e := range feed.Entries[:min(k, len(feed.Entries))] {
		m := atomID.FindStringSubmatch(e.ID)
		if m == nil || strings.EqualFold(strings.TrimSpace(e.Title), "error") {
			return nil, errWire
		}
		id := m[1] + m[2]
		out = append(out, MidproofHit{Title: e.Title, Snippet: e.Summary, CanonicalID: "arxiv:" + strings.ToLower(id), URL: "https://arxiv.org/abs/" + id})
	}
	return out, nil
}

func openAlexAbstract(index map[string][]int) (string, error) {
	// Bound expansion independently of the wire size. A single long word
	// may have thousands of positions and positions need not be dense.
	words := map[int]string{}
	remaining, end := wireLimit, 0
	for word, positions := range index {
		for _, pos := range positions {
			remaining -= len(word) + 1
			if word == "" || pos < 0 || pos >= 1<<16 || words[pos] != "" || remaining < 0 {
				return "", errWire
			}
			words[pos] = word
			end = max(end, pos+1)
		}
	}
	var b strings.Builder
	for i := range end {
		if word := words[i]; word != "" {
			b.WriteString(word)
			b.WriteByte(' ')
		}
	}
	return b.String(), nil
}

func (c MidproofClient) openAlexHits(raw []byte, k int) ([]MidproofHit, error) {
	var p struct {
		Meta struct {
			Count *int `json:"count"`
		} `json:"meta"`
		Results []struct {
			work
			DOI      string           `json:"doi"`
			Abstract string           `json:"abstract"`
			Inverted map[string][]int `json:"abstract_inverted_index"`
		} `json:"results"`
	}
	if wireJSON(raw, &p) != nil || p.Meta.Count == nil || *p.Meta.Count < len(p.Results) || p.Results == nil {
		return nil, errWire
	}
	var out []MidproofHit
	for _, w := range p.Results[:min(k, len(p.Results))] {
		if w.id() == "" || c.Credentials.ContainsSecret(w.DOI) {
			return nil, errWire
		}
		link := "https://openalex.org/" + w.id()
		h := MidproofHit{Title: w.Title, Snippet: w.Abstract, CanonicalID: link, URL: link}
		if strings.TrimSpace(h.Title) == "" {
			h.Title = w.Display
		}
		if strings.TrimSpace(h.Title) == "" {
			h.Title = "OpenAlex work " + w.id()
		}
		if doi := strings.TrimPrefix(strings.ToLower(w.DOI), "https://doi.org/"); doiURL(doi) != "" && !strings.ContainsAny(doi, "?#\\{}") {
			h.CanonicalID = "doi:" + doi
		}
		if len(w.Inverted) > 0 {
			var err error
			h.Snippet, err = openAlexAbstract(w.Inverted)
			if err != nil {
				return nil, err
			}
		}
		out = append(out, h)
	}
	return out, nil
}

func githubHits(raw []byte, k int, formal bool) ([]MidproofHit, error) {
	var p struct {
		Incomplete *bool `json:"incomplete_results"`
		Count      *int  `json:"total_count"`
		Items      []struct {
			URL     string `json:"html_url"`
			Path    string `json:"path"`
			Name    string `json:"name"`
			Body    string `json:"body"`
			Matches []struct {
				Fragment string `json:"fragment"`
			} `json:"text_matches"`
		} `json:"items"`
	}
	if wireJSON(raw, &p) != nil || p.Incomplete == nil || *p.Incomplete || p.Count == nil || *p.Count < len(p.Items) || p.Items == nil {
		return nil, errWire
	}
	var out []MidproofHit
	for _, item := range p.Items[:min(k, len(p.Items))] {
		u, err := url.Parse(item.URL)
		if err != nil || u.Scheme != "https" || u.Host != "github.com" || u.User != nil || path.Clean(u.Path) != u.Path || strings.Contains(u.Path, `\`) {
			return nil, errWire
		}
		repo, rest, ok := strings.Cut(strings.TrimPrefix(u.Path, "/"), "/blob/")
		if !ok || !repository.MatchString(repo) || formal && repo != formalRepo || !strings.Contains(rest, "/") {
			return nil, errWire
		}
		link := (&url.URL{Scheme: "https", Host: "github.com", Path: u.Path}).String()
		h := MidproofHit{Title: item.Path, CanonicalID: link, URL: link}
		if h.Title == "" {
			h.Title = item.Name
		}
		var fragments []string
		for _, match := range item.Matches {
			fragments = append(fragments, match.Fragment)
		}
		h.Snippet = strings.Join(fragments, " ")
		if h.Snippet == "" {
			h.Snippet = item.Body
		}
		out = append(out, h)
	}
	return out, nil
}
