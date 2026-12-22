package intake

import (
	"bytes"
	"context"
	"encoding/json/jsontext"
	jsonv2 "encoding/json/v2"
	"encoding/xml"
	"errors"
	"fmt"
	"html"
	"io"
	"mime"
	"net/http"
	"net/url"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"time"
	"unicode"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/tracks"
)

// AllowedRegistryHosts is the closed allowlist of public academic discovery APIs.
var AllowedRegistryHosts = []string{
	"export.arxiv.org",
	"api.openalex.org",
	"api.crossref.org",
	"www.mathnet.ru",
	"optimization-online.org",
	"api2.openreview.net",
	"api.archives-ouvertes.fr",
	"api.zbmath.org",
}

var registryOrder = []string{
	"arxiv",
	"openalex",
	"crossref",
	"mathnet",
	"optimization_online",
	"openreview",
	"hal",
	"zbmath",
}

// CheckDND loads the repository Do-Not-Duplicate registry and checks topic and
// every query before any remote call or artifact generation.
// Failure to locate or load the DND registry returns an operational error (exit 1).
func CheckDND(repoRoot, topic string, queries []string) ([]tracks.DNDMatch, error) {
	root, err := tracks.FindRepoRoot(repoRoot)
	if err != nil {
		return nil, fmt.Errorf("load DND registry root: %w", err)
	}
	reg, err := tracks.LoadDNDRegistry(root)
	if err != nil {
		return nil, fmt.Errorf("load DND registry: %w", err)
	}

	inputs := make([]string, 0, 1+len(queries))
	seen := make(map[string]bool, 1+len(queries))
	addInput := func(s string) {
		trimmed := strings.TrimSpace(s)
		if trimmed == "" || seen[trimmed] {
			return
		}
		seen[trimmed] = true
		inputs = append(inputs, trimmed)
	}
	addInput(topic)
	for _, q := range queries {
		addInput(q)
	}

	hits := []tracks.DNDMatch{}
	for _, in := range inputs {
		m, err := reg.CheckDup(in)
		if err != nil {
			return nil, fmt.Errorf("DND check failed: %w", err)
		}
		if m.Blocked {
			hits = append(hits, m)
		}
	}
	return hits, nil
}

type registryClient struct {
	httpClient *http.Client
	creds      novelty.RegistryCredentials
	hosts      []string
}

func newRegistryClient(transport http.RoundTripper, creds novelty.RegistryCredentials, hosts []string) *registryClient {
	if transport == nil {
		transport = newSafeHTTPTransport(hosts, nil, nil)
	}
	return &registryClient{
		creds: creds,
		hosts: hosts,
		httpClient: &http.Client{
			Transport: transport,
			Timeout:   RegistryRequestTimeout,
			CheckRedirect: func(req *http.Request, via []*http.Request) error {
				if len(via) > MaxRedirects {
					return errors.New("exceeded maximum redirect limit")
				}
				if creds.ContainsSecret(req.URL.String()) {
					return errors.New("<redacted-secret>")
				}
				if _, err := ValidateRemoteURL(req.URL.String(), hosts); err != nil {
					return fmt.Errorf("redirect blocked: %w", err)
				}
				// Custom headers and Referer can carry keys even on a 302.
				if len(via) > 0 && (via[0].Header.Get("X-Api-Key") != "" || via[0].URL.Query().Has("api_key")) {
					return errors.New("credentialed registry redirect blocked")
				}
				return nil
			},
		},
	}
}

func (c *registryClient) get(ctx context.Context, rawURL string, extraHeaders http.Header, addOpenAlexKey bool) ([]byte, int, http.Header, error) {
	if c.creds.ContainsSecret(rawURL) {
		return nil, 0, nil, errors.New("<redacted-secret>")
	}
	u, err := ValidateRemoteURL(rawURL, c.hosts)
	if err != nil {
		return nil, 0, nil, errors.New(scrubSecret(c.creds, err.Error()))
	}
	if addOpenAlexKey && strings.EqualFold(u.Hostname(), "api.openalex.org") && c.creds.OpenAlexKey() != "" {
		q := u.Query()
		q.Set("api_key", c.creds.OpenAlexKey())
		u.RawQuery = q.Encode()
	}
	reqURL := u.String()
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, reqURL, nil)
	if err != nil {
		return nil, 0, nil, errors.New(scrubSecret(c.creds, err.Error()))
	}
	req.Header.Set("User-Agent", "Autoresearcher/0.5 (+https://github.com/amidrent/autoresearcher)")
	for k, vals := range extraHeaders {
		for _, v := range vals {
			req.Header.Set(k, v)
		}
	}

	c.creds.AuthorizeScholar(req)
	res, err := c.httpClient.Do(req)
	if err != nil {
		return nil, 0, nil, errors.New(sanitizeTransportError(c.creds, err, reqURL))
	}
	defer res.Body.Close()

	if c.creds.ContainsSecret(res.Header.Get("Location")) {
		return nil, res.StatusCode, nil, errors.New("<redacted-secret>")
	}
	body, err := io.ReadAll(io.LimitReader(res.Body, MaxRegistryBodyBytes+1))
	if err != nil {
		return nil, res.StatusCode, res.Header, errors.New(scrubSecret(c.creds, err.Error()))
	}
	if len(body) > MaxRegistryBodyBytes {
		return nil, res.StatusCode, res.Header, errors.New("registry response exceeds 4 MiB limit")
	}
	if c.creds.ContainsSecret(string(body)) {
		return nil, res.StatusCode, nil, errors.New("<redacted-secret>")
	}
	return body, res.StatusCode, res.Header, nil
}

// DiscoverCandidates queries all 8 bounded 1-page public academic registries
// for each explicit --query string independently (NEVER --topic, NEVER local PDFs).
func DiscoverCandidates(ctx context.Context, queries []string, transport http.RoundTripper, creds novelty.RegistryCredentials) ([]string, []Candidate, []RegistryError) {
	if len(queries) == 0 {
		return []string{}, []Candidate{}, []RegistryError{}
	}
	client := newRegistryClient(transport, creds, AllowedRegistryHosts)
	queried := slices.Clone(registryOrder)
	var allCandidates []Candidate
	regErrors := []RegistryError{}

	for _, rawQuery := range queries {
		q := strings.TrimSpace(rawQuery)
		if q == "" {
			continue
		}
		for _, regName := range registryOrder {
			if ctx.Err() != nil {
				regErrors = append(regErrors, RegistryError{
					Registry: regName,
					Query:    scrubSecret(creds, q),
					Error:    scrubSecret(creds, ctx.Err().Error()),
				})
				continue
			}
			var cands []Candidate
			var err error
			switch regName {
			case "arxiv":
				cands, err = client.searchArxiv(ctx, q)
			case "openalex":
				cands, err = client.searchOpenAlex(ctx, q)
			case "crossref":
				cands, err = client.searchCrossref(ctx, q)
			case "mathnet":
				cands, err = client.searchMathNet(ctx, q)
			case "optimization_online":
				cands, err = client.searchOptimizationOnline(ctx, q)
			case "openreview":
				cands, err = client.searchOpenReview(ctx, q)
			case "hal":
				cands, err = client.searchHAL(ctx, q)
			case "zbmath":
				cands, err = client.searchZbMATH(ctx, q)
			}
			if err != nil {
				regErrors = append(regErrors, RegistryError{
					Registry: regName,
					Query:    scrubSecret(creds, q),
					Error:    scrubSecret(creds, err.Error()),
				})
				continue
			}
			for _, cand := range cands {
				allCandidates = append(allCandidates, sanitizeCandidate(cand, creds))
			}
		}
	}

	deduped := deduplicateCandidates(allCandidates)
	return queried, deduped, regErrors
}

func sanitizeCandidate(c Candidate, creds novelty.RegistryCredentials) Candidate {
	c.SourceID = scrubSecret(creds, cleanSingleLine(c.SourceID))
	c.Title = scrubSecret(creds, cleanSingleLine(c.Title))
	for i, author := range c.Authors {
		c.Authors[i] = scrubSecret(creds, cleanSingleLine(author))
	}
	c.PDFURL = scrubSecret(creds, strings.TrimSpace(c.PDFURL))
	if c.PDFURL == "<redacted-secret>" {
		c.PDFURL = ""
	}
	c.LandingURL = scrubSecret(creds, strings.TrimSpace(c.LandingURL))
	if c.LandingURL == "<redacted-secret>" {
		c.LandingURL = ""
	}
	return c
}

func cleanSingleLine(s string) string {
	s = html.UnescapeString(s)
	return strings.Join(strings.Fields(strings.TrimSpace(s)), " ")
}

func parseYearPrefix(s string) int {
	s = strings.TrimSpace(s)
	if len(s) < 4 {
		return 0
	}
	y, err := strconv.Atoi(s[:4])
	if err != nil || y < 1800 || y > 2200 {
		return 0
	}
	return y
}

// 1. arXiv Atom API
func (c *registryClient) searchArxiv(ctx context.Context, query string) ([]Candidate, error) {
	params := url.Values{
		"search_query": {"all:" + query},
		"start":        {"0"},
		"max_results":  {strconv.Itoa(MaxRegistryHitsPerQuery)},
	}
	endpoint := "https://export.arxiv.org/api/query?" + params.Encode()
	raw, status, _, err := c.get(ctx, endpoint, nil, false)
	if err != nil {
		return nil, err
	}
	if status != http.StatusOK {
		return nil, fmt.Errorf("HTTP status %d", status)
	}
	var feed struct {
		Entries []struct {
			ID        string   `xml:"id"`
			Title     string   `xml:"title"`
			Authors   []string `xml:"author>name"`
			Published string   `xml:"published"`
		} `xml:"entry"`
	}
	if err := xml.Unmarshal(raw, &feed); err != nil {
		return nil, errors.New("invalid arXiv Atom XML")
	}
	out := make([]Candidate, 0, min(len(feed.Entries), MaxRegistryHitsPerQuery))
	for _, e := range feed.Entries {
		if len(out) >= MaxRegistryHitsPerQuery {
			break
		}
		title := cleanSingleLine(e.Title)
		if title == "" || strings.EqualFold(title, "error") {
			continue
		}
		canon := CanonicalizePublicID(e.ID, "arxiv")
		if canon == "" {
			continue
		}
		body := strings.TrimPrefix(canon, "arxiv:")
		out = append(out, Candidate{
			SourceID:             canon,
			HasPublicCanonicalID: true,
			Title:                title,
			Authors:              e.Authors,
			Year:                 parseYearPrefix(e.Published),
			Registry:             "arxiv",
			PDFURL:               "https://arxiv.org/pdf/" + body + ".pdf",
			LandingURL:           "https://arxiv.org/abs/" + body,
		})
	}
	return out, nil
}

// 2. OpenAlex /works API
func (c *registryClient) searchOpenAlex(ctx context.Context, query string) ([]Candidate, error) {
	params := url.Values{
		"search":   {query},
		"select":   {"id,doi,title,authorships,publication_year,open_access,best_oa_location"},
		"per-page": {strconv.Itoa(MaxRegistryHitsPerQuery)},
	}
	endpoint := "https://api.openalex.org/works?" + params.Encode()
	raw, status, _, err := c.get(ctx, endpoint, nil, true)
	if err != nil {
		return nil, err
	}
	if status != http.StatusOK {
		return nil, fmt.Errorf("HTTP status %d", status)
	}
	var resp struct {
		Results []struct {
			ID              string `json:"id"`
			DOI             string `json:"doi"`
			Title           string `json:"title"`
			PublicationYear int    `json:"publication_year"`
			Authorships     []struct {
				Author struct {
					Name string `json:"display_name"`
				} `json:"author"`
			} `json:"authorships"`
			OpenAccess *struct {
				OAURL string `json:"oa_url"`
			} `json:"open_access"`
			BestOALocation *struct {
				PDFURL         string `json:"pdf_url"`
				LandingPageURL string `json:"landing_page_url"`
			} `json:"best_oa_location"`
		} `json:"results"`
	}
	if err := jsonv2.Unmarshal(raw, &resp); err != nil {
		return nil, errors.New("invalid OpenAlex JSON")
	}
	out := make([]Candidate, 0, min(len(resp.Results), MaxRegistryHitsPerQuery))
	for _, w := range resp.Results {
		if len(out) >= MaxRegistryHitsPerQuery {
			break
		}
		title := cleanSingleLine(w.Title)
		if title == "" {
			continue
		}
		var pdfURL, landingURL string
		if w.BestOALocation != nil {
			pdfURL = strings.TrimSpace(w.BestOALocation.PDFURL)
			landingURL = strings.TrimSpace(w.BestOALocation.LandingPageURL)
		}
		if pdfURL == "" && w.OpenAccess != nil {
			pdfURL = strings.TrimSpace(w.OpenAccess.OAURL)
		}
		if landingURL == "" {
			landingURL = strings.TrimSpace(w.ID)
		}
		canon := CanonicalizePublicID(w.DOI, "doi")
		if canon == "" {
			canon = CanonicalizePublicID(pdfURL, "arxiv")
		}
		if canon == "" {
			canon = CanonicalizePublicID(landingURL, "arxiv")
		}
		hasPub := canon != ""
		sourceID := canon
		if sourceID == "" {
			idSlug := strings.TrimPrefix(strings.TrimSpace(w.ID), "https://openalex.org/")
			if idSlug == "" {
				idSlug = sha256Hex([]byte(title))[:12]
			}
			sourceID = "openalex:" + idSlug
		}
		var authors []string
		for _, a := range w.Authorships {
			authors = append(authors, a.Author.Name)
		}
		out = append(out, Candidate{
			SourceID:             sourceID,
			HasPublicCanonicalID: hasPub,
			Title:                title,
			Authors:              authors,
			Year:                 w.PublicationYear,
			Registry:             "openalex",
			PDFURL:               pdfURL,
			LandingURL:           landingURL,
		})
	}
	return out, nil
}

// 3. Crossref /works API
func (c *registryClient) searchCrossref(ctx context.Context, query string) ([]Candidate, error) {
	params := url.Values{
		"query":  {query},
		"rows":   {strconv.Itoa(MaxRegistryHitsPerQuery)},
		"select": {"DOI,title,published,URL,link"},
	}
	endpoint := "https://api.crossref.org/works?" + params.Encode()
	raw, status, _, err := c.get(ctx, endpoint, nil, false)
	if err != nil {
		return nil, err
	}
	if status != http.StatusOK {
		return nil, fmt.Errorf("HTTP status %d", status)
	}
	var resp struct {
		Message struct {
			Items []struct {
				DOI       string   `json:"DOI"`
				Title     []string `json:"title"`
				URL       string   `json:"URL"`
				Published *struct {
					DateParts [][]int `json:"date-parts"`
				} `json:"published"`
				Link []struct {
					URL         string `json:"URL"`
					ContentType string `json:"content-type"`
				} `json:"link"`
			} `json:"items"`
		} `json:"message"`
	}
	if err := jsonv2.Unmarshal(raw, &resp); err != nil {
		return nil, errors.New("invalid Crossref JSON")
	}
	out := make([]Candidate, 0, min(len(resp.Message.Items), MaxRegistryHitsPerQuery))
	for _, item := range resp.Message.Items {
		if len(out) >= MaxRegistryHitsPerQuery {
			break
		}
		canon := CanonicalizePublicID(item.DOI, "doi")
		if canon == "" {
			continue
		}
		title := "Crossref work " + strings.TrimPrefix(canon, "doi:")
		if len(item.Title) > 0 && cleanSingleLine(item.Title[0]) != "" {
			title = cleanSingleLine(item.Title[0])
		}
		year := 0
		if item.Published != nil && len(item.Published.DateParts) > 0 && len(item.Published.DateParts[0]) > 0 {
			year = item.Published.DateParts[0][0]
		}
		pdfURL := ""
		for _, l := range item.Link {
			if strings.EqualFold(strings.TrimSpace(l.ContentType), "application/pdf") && strings.TrimSpace(l.URL) != "" {
				pdfURL = strings.TrimSpace(l.URL)
				break
			}
		}
		landing := strings.TrimSpace(item.URL)
		if landing == "" {
			landing = "https://doi.org/" + strings.TrimPrefix(canon, "doi:")
		}
		out = append(out, Candidate{
			SourceID:             canon,
			HasPublicCanonicalID: true,
			Title:                title,
			Year:                 year,
			Registry:             "crossref",
			PDFURL:               pdfURL,
			LandingURL:           landing,
		})
	}
	return out, nil
}

// Windows-1251 encoding/decoding matching internal/novelty/providers.go for Math-Net.Ru.
var cp1251High = []rune("ЂЃ‚ѓ„…†‡€‰Љ‹ЊЌЋЏђ‘’“”•–—\uFFFD™љ›њќћџ" +
	"\u00a0ЎўЈ¤Ґ¦§Ё©Є«¬\u00ad®Ї°±Ііґµ¶·ё№є»јЅѕї" +
	"АБВГДЕЖЗИЙКЛМНОПРСТУФХЦЧШЩЪЫЬЭЮЯабвгдежзийклмнопрстуфхцчшщъыьэюя")

func encodeCP1251(text string) (string, error) {
	var encoded strings.Builder
	for _, r := range text {
		if r < utf8.RuneSelf {
			encoded.WriteByte(byte(r))
			continue
		}
		i := slices.Index(cp1251High, r)
		if i < 0 || r == utf8.RuneError {
			return "", errors.New("query contains characters unsupported by CP1251")
		}
		encoded.WriteByte(0x80 + byte(i))
	}
	return encoded.String(), nil
}

func decodeMathNetHTML(raw []byte, contentType string) (string, error) {
	if utf8.Valid(raw) {
		return string(raw), nil
	}
	_, params, err := mime.ParseMediaType(contentType)
	charset := strings.ToLower(params["charset"])
	if err != nil || (charset != "" && charset != "windows-1251" && charset != "cp1251") {
		return "", errors.New("unsupported Math-Net.Ru charset")
	}
	var decoded strings.Builder
	for _, b := range raw {
		if b < utf8.RuneSelf {
			decoded.WriteByte(b)
		} else if b == 0x98 {
			return "", errors.New("invalid CP1251 byte")
		} else {
			decoded.WriteRune(cp1251High[b-0x80])
		}
	}
	return decoded.String(), nil
}

var (
	mathnetChallengeRe   = regexp.MustCompile(`(?i)captcha|cloudflare|access denied|verify you are human|just a moment|challenge-platform`)
	mathnetArticleLinkRe = regexp.MustCompile(`(?i)<a\s+[^>]*href="((?:https?://(?:www\.)?mathnet\.ru)?(?:/(?:eng|rus)/[a-z0-9_]+/[0-9]+(?:\?[^"]*)?|/[a-z][a-z0-9_]*[0-9]+(?:\?[^"]*)?|/php/archive\.phtml\?[^"]*wshow=paper[^"]*))"[^>]*>([^<]+)</a>`)
	mathnetPDFLinkRe     = regexp.MustCompile(`(?i)href="((?:https?://(?:www\.)?mathnet\.ru)?/[^"\s?]+\.pdf(?:\?[^"\s]*)?)"`)
	mathnetBlockTagRe    = regexp.MustCompile(`(?i)<(/?)(div|li|tr|article|section|body|html)\b[^>]*>`)
	mathnetPathDocIDRe   = regexp.MustCompile(`(?i)^/(?:(?:eng|rus)/)?([a-z][a-z0-9_]*)/([0-9]+)(?:\.pdf)?$`)
	mathnetFlatDocIDRe   = regexp.MustCompile(`(?i)^/([a-z][a-z_]*)([0-9]+)(?:\.pdf)?$`)
	mathnetSepFileIDRe   = regexp.MustCompile(`(?i)^([a-z][a-z0-9_]*)[_-]([0-9]+)\.pdf$`)
	mathnetFlatFileIDRe  = regexp.MustCompile(`(?i)^([a-z][a-z_]*)([0-9]+)\.pdf$`)
	mathnetNumFileIDRe   = regexp.MustCompile(`(?i)^([0-9]+)\.pdf$`)
	yearRe               = regexp.MustCompile(`\b(19[5-9][0-9]|20[0-9]{2})\b`)
)

const mathnetContainerMaxTailBytes = 2048

func mathnetContainerSlice(page string, anchorStart, anchorEnd, nextAnchorStart int) (string, bool) {
	naturalLimit := min(nextAnchorStart, len(page))
	limit := naturalLimit
	truncated := false
	if capEnd := anchorEnd + mathnetContainerMaxTailBytes; capEnd < limit {
		limit = capEnd
		truncated = true
	}
	if anchorEnd >= limit {
		return page[anchorStart:anchorEnd], true
	}
	tail := page[anchorEnd:limit]
	depth := map[string]int{}
	for _, tm := range mathnetBlockTagRe.FindAllStringSubmatchIndex(tail, -1) {
		isClose := tm[2] != tm[3]
		tag := strings.ToLower(tail[tm[4]:tm[5]])
		if isClose {
			if depth[tag] == 0 {
				return page[anchorStart : anchorEnd+tm[0]], true
			}
			depth[tag]--
		} else {
			depth[tag]++
		}
	}
	return page[anchorStart:limit], !truncated
}

func extractMathNetDocID(rawURL string) (journal, docID string) {
	u, err := url.Parse(strings.TrimSpace(rawURL))
	if err != nil {
		return "", ""
	}
	q := u.Query()
	if pid := strings.TrimSpace(q.Get("paperid")); pid != "" {
		return strings.ToLower(strings.TrimSpace(q.Get("jrnid"))), pid
	}
	p := strings.TrimSpace(u.Path)
	if m := mathnetPathDocIDRe.FindStringSubmatch(p); m != nil {
		return strings.ToLower(m[1]), m[2]
	}
	if m := mathnetFlatDocIDRe.FindStringSubmatch(p); m != nil {
		return strings.ToLower(m[1]), m[2]
	}
	base := p
	if idx := strings.LastIndex(base, "/"); idx >= 0 {
		base = base[idx+1:]
	}
	if m := mathnetSepFileIDRe.FindStringSubmatch(base); m != nil {
		return strings.ToLower(m[1]), m[2]
	}
	if m := mathnetFlatFileIDRe.FindStringSubmatch(base); m != nil {
		return strings.ToLower(m[1]), m[2]
	}
	if m := mathnetNumFileIDRe.FindStringSubmatch(base); m != nil {
		return "", m[1]
	}
	return "", ""
}

type mathNetPDFMatchKind int

const (
	mathNetPDFMismatch mathNetPDFMatchKind = iota
	mathNetPDFUnidentified
	mathNetPDFPositiveMatch
)

func classifyMathNetPDF(articleURL, pdfURL string) mathNetPDFMatchKind {
	artJrn, artID := extractMathNetDocID(articleURL)
	pdfJrn, pdfID := extractMathNetDocID(pdfURL)
	if pdfID == "" {
		return mathNetPDFUnidentified
	}
	if artID == "" || pdfID != artID {
		return mathNetPDFMismatch
	}
	if artJrn != "" && pdfJrn != "" && pdfJrn != artJrn {
		return mathNetPDFMismatch
	}
	return mathNetPDFPositiveMatch
}

func selectMathNetContainerPDF(articleURL, container string, containerComplete bool) string {
	seen := map[string]bool{}
	var candidates []string
	for _, pm := range mathnetPDFLinkRe.FindAllStringSubmatch(container, -1) {
		candPDF := normalizeMathNetURL(html.UnescapeString(pm[1]))
		if candPDF == "" || seen[candPDF] {
			continue
		}
		seen[candPDF] = true
		candidates = append(candidates, candPDF)
	}
	if len(candidates) == 0 {
		return ""
	}
	for _, candPDF := range candidates {
		if classifyMathNetPDF(articleURL, candPDF) == mathNetPDFPositiveMatch {
			return candPDF
		}
	}
	if containerComplete && len(candidates) == 1 && classifyMathNetPDF(articleURL, candidates[0]) == mathNetPDFUnidentified {
		return candidates[0]
	}
	return ""
}

// 4. Math-Net.Ru HTML search
func (c *registryClient) searchMathNet(ctx context.Context, query string) ([]Candidate, error) {
	encodedQ, err := encodeCP1251(query)
	if err != nil {
		return nil, err
	}
	params := url.Values{
		"jrnid":       {""},
		"wshow":       {"search"},
		"option_lang": {"eng"},
		"search":      {encodedQ},
	}
	endpoint := "https://www.mathnet.ru/php/search.phtml?" + params.Encode()
	headers := http.Header{
		"Accept": {"text/html,application/xhtml+xml"},
	}
	raw, status, respHeaders, err := c.get(ctx, endpoint, headers, false)
	if err != nil {
		return nil, err
	}
	if status != http.StatusOK {
		return nil, fmt.Errorf("HTTP status %d", status)
	}
	page, err := decodeMathNetHTML(raw, respHeaders.Get("Content-Type"))
	if err != nil {
		return nil, err
	}
	if mathnetChallengeRe.MatchString(page) {
		return nil, errors.New("Math-Net.Ru returned anti-bot challenge")
	}
	out := []Candidate{}
	seen := map[string]bool{}
	pdfMatches := mathnetPDFLinkRe.FindAllStringSubmatch(page, -1)
	pdfQueue := make([]string, 0, len(pdfMatches))
	for _, pm := range pdfMatches {
		link := normalizeMathNetURL(html.UnescapeString(pm[1]))
		if link != "" {
			pdfQueue = append(pdfQueue, link)
		}
	}
	articleMatches := mathnetArticleLinkRe.FindAllStringSubmatchIndex(page, -1)
	for i, m := range articleMatches {
		if len(out) >= MaxRegistryHitsPerQuery {
			break
		}
		href := html.UnescapeString(page[m[2]:m[3]])
		title := cleanSingleLine(page[m[4]:m[5]])
		if title == "" {
			continue
		}
		fullURL := normalizeMathNetURL(href)
		if fullURL == "" || seen[fullURL] {
			continue
		}
		seen[fullURL] = true
		canon := CanonicalizePublicID(fullURL, "mathnet")

		nextAnchor := len(page)
		if i+1 < len(articleMatches) {
			nextAnchor = articleMatches[i+1][0]
		}
		container, containerComplete := mathnetContainerSlice(page, m[0], m[1], nextAnchor)

		pdfURL := selectMathNetContainerPDF(fullURL, container, containerComplete)
		year := 0
		if ym := yearRe.FindStringSubmatch(container); ym != nil {
			year, _ = strconv.Atoi(ym[1])
		}
		hasPub := canon != ""
		sourceID := canon
		if sourceID == "" {
			sourceID = "mnref:" + sha256Hex([]byte(fullURL))[:12]
		}
		out = append(out, Candidate{
			SourceID:             sourceID,
			HasPublicCanonicalID: hasPub,
			Title:                title,
			Year:                 year,
			Registry:             "mathnet",
			PDFURL:               pdfURL,
			LandingURL:           fullURL,
		})
	}
	// If only direct PDF links appeared without article wrappers, emit them safely.
	if len(out) == 0 {
		for _, link := range pdfQueue {
			if len(out) >= MaxRegistryHitsPerQuery {
				break
			}
			if seen[link] {
				continue
			}
			seen[link] = true
			out = append(out, Candidate{
				SourceID:             "mnref:" + sha256Hex([]byte(link))[:12],
				HasPublicCanonicalID: false,
				Title:                "Math-Net.Ru PDF " + sha256Hex([]byte(link))[:8],
				Registry:             "mathnet",
				PDFURL:               link,
				LandingURL:           link,
			})
		}
	}
	return out, nil
}

func normalizeMathNetURL(href string) string {
	href = strings.TrimSpace(href)
	if href == "" || strings.HasPrefix(href, "//") {
		return ""
	}
	if strings.HasPrefix(href, "/") {
		href = "https://www.mathnet.ru" + href
	} else if strings.HasPrefix(strings.ToLower(href), "http://") {
		href = "https://" + href[len("http://"):]
	}
	u, err := ValidateRemoteURL(href, []string{"www.mathnet.ru", "mathnet.ru"})
	if err != nil {
		return ""
	}
	return u.String()
}

var (
	optOnlineArticleRe = regexp.MustCompile(`(?is)<article\b[^>]*>(.*?)</article>`)
	optOnlineTitleRe   = regexp.MustCompile(`(?is)<h[1-4][^>]*>\s*(?:<a\s+[^>]*href="([^"]+)"[^>]*>)?(.*?)(?:</a>)?\s*</h[1-4]>`)
	optOnlinePDFRe     = regexp.MustCompile(`(?i)href="((?:https?://optimization-online\.org)?/[^"\s?]+\.pdf(?:\?[^"\s]*)?)"`)
	htmlTagRe          = regexp.MustCompile(`<[^>]+>`)
)

func normalizeOptOnlinePDFURL(href string) string {
	href = strings.TrimSpace(html.UnescapeString(href))
	if href == "" || strings.HasPrefix(href, "//") {
		return ""
	}
	if strings.HasPrefix(href, "/") {
		href = "https://optimization-online.org" + href
	} else if strings.HasPrefix(strings.ToLower(href), "http://") {
		href = "https://" + href[len("http://"):]
	}
	u, err := ValidateRemoteURL(href, []string{"optimization-online.org"})
	if err != nil {
		return ""
	}
	return u.String()
}

// 5. Optimization Online (HTML / RSS / WP JSON on optimization-online.org)
func (c *registryClient) searchOptimizationOnline(ctx context.Context, query string) ([]Candidate, error) {
	params := url.Values{"s": {query}}
	return c.optimizationOnline(ctx, "https://optimization-online.org/?"+params.Encode())
}

func (c *registryClient) optimizationOnline(ctx context.Context, endpoint string) ([]Candidate, error) {
	raw, status, respHeaders, err := c.get(ctx, endpoint, nil, false)
	if err != nil {
		return nil, err
	}
	if status != http.StatusOK {
		return nil, fmt.Errorf("HTTP status %d", status)
	}
	ct := strings.ToLower(respHeaders.Get("Content-Type"))
	trimmed := bytes.TrimSpace(raw)

	// Support WP JSON array if returned.
	if strings.Contains(ct, "json") || bytes.HasPrefix(trimmed, []byte("[")) {
		var posts []struct {
			ID    int    `json:"id"`
			Date  string `json:"date"`
			Link  string `json:"link"`
			Title struct {
				Rendered string `json:"rendered"`
			} `json:"title"`
			Content struct {
				Rendered string `json:"rendered"`
			} `json:"content"`
		}
		if err := jsonv2.Unmarshal(raw, &posts); err == nil {
			out := make([]Candidate, 0, min(len(posts), MaxRegistryHitsPerQuery))
			for _, p := range posts {
				if len(out) >= MaxRegistryHitsPerQuery {
					break
				}
				title := cleanSingleLine(htmlTagRe.ReplaceAllString(p.Title.Rendered, " "))
				if title == "" {
					continue
				}
				pdfURL := ""
				if pm := optOnlinePDFRe.FindStringSubmatch(p.Content.Rendered); pm != nil {
					pdfURL = normalizeOptOnlinePDFURL(pm[1])
				}
				idSlug := strconv.Itoa(p.ID)
				if p.ID <= 0 {
					idSlug = sha256Hex([]byte(p.Link + title))[:12]
				}
				out = append(out, Candidate{
					SourceID:             "optonline:" + idSlug,
					HasPublicCanonicalID: false,
					Title:                title,
					Year:                 parseYearPrefix(p.Date),
					Registry:             "optimization_online",
					PDFURL:               pdfURL,
					LandingURL:           strings.TrimSpace(p.Link),
				})
			}
			return out, nil
		}
	}

	// Support RSS/XML feed if returned.
	if strings.Contains(ct, "xml") || bytes.HasPrefix(trimmed, []byte("<?xml")) || bytes.HasPrefix(trimmed, []byte("<rss")) {
		var rss struct {
			Items []struct {
				Title       string `xml:"title"`
				Link        string `xml:"link"`
				PubDate     string `xml:"pubDate"`
				Description string `xml:"description"`
			} `xml:"channel>item"`
		}
		if err := xml.Unmarshal(raw, &rss); err == nil {
			out := make([]Candidate, 0, min(len(rss.Items), MaxRegistryHitsPerQuery))
			for _, it := range rss.Items {
				if len(out) >= MaxRegistryHitsPerQuery {
					break
				}
				title := cleanSingleLine(it.Title)
				if title == "" {
					continue
				}
				pdfURL := ""
				if pm := optOnlinePDFRe.FindStringSubmatch(it.Description + " " + it.Link); pm != nil {
					pdfURL = normalizeOptOnlinePDFURL(pm[1])
				}
				year := 0
				if ym := yearRe.FindStringSubmatch(it.PubDate); ym != nil {
					year, _ = strconv.Atoi(ym[1])
				}
				out = append(out, Candidate{
					SourceID:             "optonline:" + sha256Hex([]byte(it.Link + title))[:12],
					HasPublicCanonicalID: false,
					Title:                title,
					Year:                 year,
					Registry:             "optimization_online",
					PDFURL:               pdfURL,
					LandingURL:           strings.TrimSpace(it.Link),
				})
			}
			return out, nil
		}
	}

	// Parse HTML articles / direct PDF links.
	page := string(raw)
	out := []Candidate{}
	seen := map[string]bool{}
	for _, am := range optOnlineArticleRe.FindAllStringSubmatch(page, -1) {
		if len(out) >= MaxRegistryHitsPerQuery {
			break
		}
		block := am[1]
		title, link := "", ""
		if tm := optOnlineTitleRe.FindStringSubmatch(block); tm != nil {
			link = strings.TrimSpace(html.UnescapeString(tm[1]))
			title = cleanSingleLine(htmlTagRe.ReplaceAllString(tm[2], " "))
		}
		pdfURL := ""
		if pm := optOnlinePDFRe.FindStringSubmatch(block); pm != nil {
			pdfURL = normalizeOptOnlinePDFURL(pm[1])
		}
		if title == "" && pdfURL == "" {
			continue
		}
		if title == "" {
			title = "Optimization Online Preprint"
		}
		year := 0
		if ym := yearRe.FindStringSubmatch(block); ym != nil {
			year, _ = strconv.Atoi(ym[1])
		}
		key := link + "|" + pdfURL + "|" + title
		if seen[key] {
			continue
		}
		seen[key] = true
		out = append(out, Candidate{
			SourceID:             "optonline:" + sha256Hex([]byte(key))[:12],
			HasPublicCanonicalID: false,
			Title:                title,
			Year:                 year,
			Registry:             "optimization_online",
			PDFURL:               pdfURL,
			LandingURL:           link,
		})
	}
	if len(out) == 0 {
		for _, pm := range optOnlinePDFRe.FindAllStringSubmatch(page, -1) {
			if len(out) >= MaxRegistryHitsPerQuery {
				break
			}
			pdfURL := normalizeOptOnlinePDFURL(pm[1])
			if pdfURL == "" || seen[pdfURL] {
				continue
			}
			seen[pdfURL] = true
			out = append(out, Candidate{
				SourceID:             "optonline:" + sha256Hex([]byte(pdfURL))[:12],
				HasPublicCanonicalID: false,
				Title:                "Optimization Online PDF " + sha256Hex([]byte(pdfURL))[:8],
				Registry:             "optimization_online",
				PDFURL:               pdfURL,
				LandingURL:           pdfURL,
			})
		}
	}
	return out, nil
}

func decodeOpenReviewField(raw jsontext.Value) string {
	if len(raw) == 0 {
		return ""
	}
	var s string
	if jsonv2.Unmarshal(raw, &s) == nil {
		return strings.TrimSpace(s)
	}
	var obj struct {
		Value string `json:"value"`
	}
	if jsonv2.Unmarshal(raw, &obj) == nil {
		return strings.TrimSpace(obj.Value)
	}
	return ""
}

// 6. OpenReview v2 API
func (c *registryClient) searchOpenReview(ctx context.Context, query string) ([]Candidate, error) {
	params := url.Values{
		"term":   {query},
		"source": {"forum"},
		"limit":  {strconv.Itoa(MaxRegistryHitsPerQuery)},
		"offset": {"0"},
	}
	endpoint := "https://api2.openreview.net/notes/search?" + params.Encode()
	raw, status, _, err := c.get(ctx, endpoint, nil, false)
	if err != nil {
		return nil, err
	}
	if status != http.StatusOK {
		return nil, fmt.Errorf("HTTP status %d", status)
	}
	var resp struct {
		Notes []struct {
			ID      string `json:"id"`
			Forum   string `json:"forum"`
			CDate   int64  `json:"cdate"`
			TCDate  int64  `json:"tcdate"`
			Content struct {
				Title jsontext.Value `json:"title"`
				PDF   jsontext.Value `json:"pdf"`
			} `json:"content"`
		} `json:"notes"`
	}
	if err := jsonv2.Unmarshal(raw, &resp); err != nil {
		return nil, errors.New("invalid OpenReview JSON")
	}
	out := make([]Candidate, 0, min(len(resp.Notes), MaxRegistryHitsPerQuery))
	for _, n := range resp.Notes {
		if len(out) >= MaxRegistryHitsPerQuery {
			break
		}
		forum := strings.TrimSpace(n.Forum)
		if forum == "" {
			forum = strings.TrimSpace(n.ID)
		}
		if forum == "" {
			continue
		}
		title := cleanSingleLine(decodeOpenReviewField(n.Content.Title))
		if title == "" {
			title = "OpenReview Note " + forum
		}
		pdfVal := decodeOpenReviewField(n.Content.PDF)
		pdfURL := "https://openreview.net/pdf?id=" + url.QueryEscape(forum)
		if strings.HasPrefix(pdfVal, "/pdf") {
			pdfURL = "https://openreview.net" + pdfVal
		} else if strings.HasPrefix(pdfVal, "https://openreview.net/") {
			pdfURL = pdfVal
		}
		year := 0
		ts := n.CDate
		if ts == 0 {
			ts = n.TCDate
		}
		if ts > 0 {
			year = time.UnixMilli(ts).UTC().Year()
		}
		out = append(out, Candidate{
			SourceID:             "openreview:" + forum,
			HasPublicCanonicalID: false,
			Title:                title,
			Year:                 year,
			Registry:             "openreview",
			PDFURL:               pdfURL,
			LandingURL:           "https://openreview.net/forum?id=" + url.QueryEscape(forum),
		})
	}
	return out, nil
}

// 7. HAL Open Archive API
func (c *registryClient) searchHAL(ctx context.Context, query string) ([]Candidate, error) {
	params := url.Values{
		"q":    {query},
		"rows": {strconv.Itoa(MaxRegistryHitsPerQuery)},
		"wt":   {"json"},
		"fl":   {"halId_s,title_s,label_s,uri_s,doiId_s,arxivId_s,fileMain_s,producedDateY_i"},
	}
	endpoint := "https://api.archives-ouvertes.fr/search/?" + params.Encode()
	raw, status, _, err := c.get(ctx, endpoint, nil, false)
	if err != nil {
		return nil, err
	}
	if status != http.StatusOK {
		return nil, fmt.Errorf("HTTP status %d", status)
	}
	var resp struct {
		Response struct {
			Docs []struct {
				ID       string   `json:"halId_s"`
				Title    []string `json:"title_s"`
				Label    string   `json:"label_s"`
				URI      string   `json:"uri_s"`
				DOI      string   `json:"doiId_s"`
				Arxiv    string   `json:"arxivId_s"`
				FileMain string   `json:"fileMain_s"`
				Year     int      `json:"producedDateY_i"`
			} `json:"docs"`
		} `json:"response"`
	}
	if err := jsonv2.Unmarshal(raw, &resp); err != nil {
		return nil, errors.New("invalid HAL JSON")
	}
	out := make([]Candidate, 0, min(len(resp.Response.Docs), MaxRegistryHitsPerQuery))
	for _, d := range resp.Response.Docs {
		if len(out) >= MaxRegistryHitsPerQuery {
			break
		}
		title := cleanSingleLine(d.Label)
		if len(d.Title) > 0 && cleanSingleLine(d.Title[0]) != "" {
			title = cleanSingleLine(d.Title[0])
		}
		if title == "" {
			continue
		}
		canon := CanonicalizePublicID(d.DOI, "doi")
		if canon == "" {
			canon = CanonicalizePublicID(d.Arxiv, "arxiv")
		}
		hasPub := canon != ""
		sourceID := canon
		if sourceID == "" {
			if strings.TrimSpace(d.ID) != "" {
				sourceID = "hal:" + strings.TrimSpace(d.ID)
			} else {
				sourceID = "hal:" + sha256Hex([]byte(title))[:12]
			}
		}
		pdfURL := strings.TrimSpace(d.FileMain)
		if pdfURL == "" && strings.TrimSpace(d.ID) != "" {
			pdfURL = "https://hal.science/" + url.PathEscape(strings.TrimSpace(d.ID)) + "/document"
		}
		landing := strings.TrimSpace(d.URI)
		if landing == "" && strings.TrimSpace(d.ID) != "" {
			landing = "https://hal.science/" + url.PathEscape(strings.TrimSpace(d.ID))
		}
		out = append(out, Candidate{
			SourceID:             sourceID,
			HasPublicCanonicalID: hasPub,
			Title:                title,
			Year:                 d.Year,
			Registry:             "hal",
			PDFURL:               pdfURL,
			LandingURL:           landing,
		})
	}
	return out, nil
}

// 8. zbMATH Open API
func (c *registryClient) searchZbMATH(ctx context.Context, query string) ([]Candidate, error) {
	params := url.Values{
		"search_string":    {query},
		"results_per_page": {strconv.Itoa(MaxRegistryHitsPerQuery)},
		"page":             {"0"},
	}
	endpoint := "https://api.zbmath.org/v1/document/_search?" + params.Encode()
	raw, status, _, err := c.get(ctx, endpoint, nil, false)
	if err != nil {
		return nil, err
	}
	var envelope struct {
		Status struct {
			Code         int    `json:"status_code"`
			InternalCode string `json:"internal_code"`
		} `json:"status"`
		Result jsontext.Value `json:"result"`
	}
	if err := jsonv2.Unmarshal(raw, &envelope); err != nil {
		if status != http.StatusOK {
			return nil, fmt.Errorf("HTTP status %d", status)
		}
		return nil, errors.New("invalid zbMATH JSON")
	}
	if status == http.StatusNotFound && envelope.Status.InternalCode == "successful access. No results found." {
		return []Candidate{}, nil
	}
	if status != http.StatusOK {
		return nil, fmt.Errorf("HTTP status %d", status)
	}
	var results []struct {
		ID         int            `json:"id"`
		Identifier string         `json:"identifier"`
		URL        string         `json:"zbmath_url"`
		Title      jsontext.Value `json:"title"`
		Year       jsontext.Value `json:"year"`
		Links      []struct {
			Type       string `json:"type"`
			Identifier string `json:"identifier"`
			URL        string `json:"url"`
		} `json:"links"`
	}
	if err := jsonv2.Unmarshal(envelope.Result, &results); err != nil {
		return nil, errors.New("invalid zbMATH result list")
	}
	out := make([]Candidate, 0, min(len(results), MaxRegistryHitsPerQuery))
	for _, r := range results {
		if len(out) >= MaxRegistryHitsPerQuery {
			break
		}
		title := decodeZbTitle(r.Title)
		if title == "" {
			continue
		}
		year := decodeZbYear(r.Year)
		canon := ""
		pdfURL := ""
		for _, l := range r.Links {
			lt := strings.ToLower(strings.TrimSpace(l.Type))
			if canon == "" && lt == "doi" {
				canon = CanonicalizePublicID(l.Identifier, "doi")
				if canon == "" {
					canon = CanonicalizePublicID(l.URL, "doi")
				}
			}
			if lt == "arxiv" {
				if aid := CanonicalizePublicID(l.Identifier, "arxiv"); aid != "" {
					if canon == "" {
						canon = aid
					}
					if pdfURL == "" {
						pdfURL = "https://arxiv.org/pdf/" + strings.TrimPrefix(aid, "arxiv:") + ".pdf"
					}
				} else if aid := CanonicalizePublicID(l.URL, "arxiv"); aid != "" {
					if canon == "" {
						canon = aid
					}
					if pdfURL == "" {
						pdfURL = "https://arxiv.org/pdf/" + strings.TrimPrefix(aid, "arxiv:") + ".pdf"
					}
				}
			}
		}
		hasPub := canon != ""
		sourceID := canon
		if sourceID == "" {
			id := strings.TrimSpace(r.Identifier)
			if id == "" && r.ID > 0 {
				id = strconv.Itoa(r.ID)
			}
			if id == "" {
				id = sha256Hex([]byte(title))[:12]
			}
			sourceID = "zbmath:" + id
		}
		landing := strings.TrimSpace(r.URL)
		if landing == "" && r.Identifier != "" {
			landing = "https://zbmath.org/" + url.PathEscape(r.Identifier)
		}
		out = append(out, Candidate{
			SourceID:             sourceID,
			HasPublicCanonicalID: hasPub,
			Title:                title,
			Year:                 year,
			Registry:             "zbmath",
			PDFURL:               pdfURL,
			LandingURL:           landing,
		})
	}
	return out, nil
}

func decodeZbTitle(raw jsontext.Value) string {
	if len(raw) == 0 {
		return ""
	}
	var s string
	if jsonv2.Unmarshal(raw, &s) == nil {
		return cleanSingleLine(s)
	}
	var obj struct {
		Title string `json:"title"`
	}
	if jsonv2.Unmarshal(raw, &obj) == nil {
		return cleanSingleLine(obj.Title)
	}
	return ""
}

func decodeZbYear(raw jsontext.Value) int {
	if len(raw) == 0 {
		return 0
	}
	var y int
	if jsonv2.Unmarshal(raw, &y) == nil {
		return y
	}
	var s string
	if jsonv2.Unmarshal(raw, &s) == nil {
		return parseYearPrefix(s)
	}
	return 0
}

func normalizedTitleKey(title string) string {
	words := strings.FieldsFunc(strings.ToLower(title), func(r rune) bool {
		return !unicode.IsLetter(r) && !unicode.IsDigit(r)
	})
	return strings.Join(words, " ")
}

func hasAllowlistedPDF(rawURL string) bool {
	if rawURL == "" {
		return false
	}
	_, err := ValidateRemoteURL(rawURL, AllowedPDFHosts)
	return err == nil
}

func mergeCandidate(dst *Candidate, src Candidate) {
	if !dst.HasPublicCanonicalID && src.HasPublicCanonicalID {
		dst.SourceID = src.SourceID
		dst.HasPublicCanonicalID = true
	}
	if dst.Title == "" && src.Title != "" {
		dst.Title = src.Title
	}
	if dst.Year == 0 && src.Year > 0 {
		dst.Year = src.Year
	}
	if dst.LandingURL == "" && src.LandingURL != "" {
		dst.LandingURL = src.LandingURL
	}
	if !hasAllowlistedPDF(dst.PDFURL) && hasAllowlistedPDF(src.PDFURL) {
		dst.PDFURL = src.PDFURL
	} else if dst.PDFURL == "" && src.PDFURL != "" {
		dst.PDFURL = src.PDFURL
	}
}

func deduplicateCandidates(in []Candidate) []Candidate {
	if len(in) == 0 {
		return []Candidate{}
	}
	out := make([]Candidate, 0, len(in))
	byCanon := make(map[string]int, len(in))
	bySourceID := make(map[string]int, len(in))
	byTitle := make(map[string]int, len(in))

	for _, c := range in {
		idx := -1
		if c.HasPublicCanonicalID {
			if prev, ok := byCanon[c.SourceID]; ok {
				idx = prev
			}
		}
		if idx < 0 && c.SourceID != "" {
			if prev, ok := bySourceID[c.SourceID]; ok {
				idx = prev
			}
		}
		tKey := normalizedTitleKey(c.Title)
		if idx < 0 && len(tKey) >= 8 {
			if prev, ok := byTitle[tKey]; ok {
				// Only merge by title when canonical IDs don't conflict.
				existing := out[prev]
				if !existing.HasPublicCanonicalID || !c.HasPublicCanonicalID || existing.SourceID == c.SourceID {
					idx = prev
				}
			}
		}
		if idx >= 0 {
			mergeCandidate(&out[idx], c)
			if out[idx].HasPublicCanonicalID {
				byCanon[out[idx].SourceID] = idx
			}
			if out[idx].SourceID != "" {
				bySourceID[out[idx].SourceID] = idx
			}
			continue
		}
		idx = len(out)
		out = append(out, c)
		if c.HasPublicCanonicalID {
			byCanon[c.SourceID] = idx
		}
		if c.SourceID != "" {
			bySourceID[c.SourceID] = idx
		}
		if len(tKey) >= 8 {
			byTitle[tKey] = idx
		}
	}

	// Deterministic stable priority:
	// Tier 0: Public canonical ID + allowlisted PDF URL
	// Tier 1: Allowlisted PDF URL
	// Tier 2: Public canonical ID (with or without unallowlisted PDF URL)
	// Tier 3: Other metadata candidates
	tier := func(c Candidate) int {
		allowPDF := hasAllowlistedPDF(c.PDFURL)
		switch {
		case c.HasPublicCanonicalID && allowPDF:
			return 0
		case allowPDF:
			return 1
		case c.HasPublicCanonicalID:
			return 2
		default:
			return 3
		}
	}
	slices.SortStableFunc(out, func(a, b Candidate) int {
		ta, tb := tier(a), tier(b)
		if ta < tb {
			return -1
		}
		if ta > tb {
			return 1
		}
		return 0
	})
	return out
}
