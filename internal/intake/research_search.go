package intake

import (
	"bytes"
	"cmp"
	"context"
	json "encoding/json/v2"
	"errors"
	"io"
	"net/http"
	"net/url"
	"slices"
	"strconv"
	"strings"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
)

var researchHosts = []string{"export.arxiv.org", "api.openalex.org", "api.semanticscholar.org", "optimization-online.org"}

// This transport is a complete replacement for HTTP, including PDF fetches.
// Never interpret a path from an API response as a fixture pathname.
type fixtureTransport struct{ dir *proof.PinnedDir }

func (f fixtureTransport) RoundTrip(req *http.Request) (*http.Response, error) {
	name := map[string]string{
		"export.arxiv.org": "arxiv.xml", "api.openalex.org": "openalex.json",
		"api.semanticscholar.org": "semantic_scholar.json", "optimization-online.org": "optimization_online.json",
	}[req.URL.Hostname()]
	limit := MaxRegistryBodyBytes
	if req.Header.Get("Accept") == "application/pdf" {
		name = sha256Hex([]byte(req.URL.String())) + ".pdf"
		limit = MaxRemotePDFBytes
	}
	body, err := f.dir.ReadFile(name, int64(limit))
	if err != nil {
		return nil, errors.New("missing or unsafe research fixture")
	}
	return &http.Response{StatusCode: http.StatusOK, Header: http.Header{}, Body: io.NopCloser(bytes.NewReader(body))}, nil
}

func (c *registryClient) searchScholar(ctx context.Context, query string) ([]Candidate, error) {
	params := url.Values{"query": {query}, "limit": {strconv.Itoa(MaxRegistryHitsPerQuery)},
		"fields": {"paperId,title,authors,year,externalIds,openAccessPdf"}}
	raw, status, _, err := c.get(ctx, "https://api.semanticscholar.org/graph/v1/paper/search?"+params.Encode(), nil, false)
	var response struct {
		Data []struct {
			ID      string `json:"paperId"`
			Title   string `json:"title"`
			Year    int    `json:"year"`
			Authors []struct {
				Name string `json:"name"`
			} `json:"authors"`
			IDs struct {
				DOI   string `json:"DOI"`
				Arxiv string `json:"ArXiv"`
			} `json:"externalIds"`
			PDF struct {
				URL string `json:"url"`
			} `json:"openAccessPdf"`
		} `json:"data"`
	}
	if err != nil || status != http.StatusOK || json.Unmarshal(raw, &response) != nil || len(response.Data) > MaxRegistryHitsPerQuery {
		return nil, errors.New("invalid or unavailable Semantic Scholar results")
	}
	var hits []Candidate
	for _, item := range response.Data {
		if item.ID == "" || strings.TrimSpace(item.Title) == "" {
			continue
		}
		hit := Candidate{Title: item.Title, Year: item.Year, Registry: "semantic_scholar", PDFURL: item.PDF.URL}
		for _, a := range item.Authors {
			hit.Authors = append(hit.Authors, a.Name)
		}
		hit.SourceID = CanonicalizePublicID(item.IDs.DOI, "doi")
		if arxiv := CanonicalizePublicID(item.IDs.Arxiv, "arxiv"); arxiv != "" && !hasAllowlistedPDF(hit.PDFURL) {
			hit.SourceID, hit.PDFURL = arxiv, arxivPDF(arxiv)
		}
		if hit.SourceID == "" {
			hit.SourceID = CanonicalizePublicID(hit.PDFURL, "arxiv")
		}
		hit.HasPublicCanonicalID = hit.SourceID != ""
		hits = append(hits, hit)
	}
	return hits, nil
}

func arxivPDF(id string) string {
	return "https://arxiv.org/pdf/" + strings.TrimPrefix(id, "arxiv:") + ".pdf"
}

func (c *registryClient) searchWP(ctx context.Context, query string) ([]Candidate, error) {
	params := url.Values{"search": {query}, "per_page": {strconv.Itoa(MaxRegistryHitsPerQuery)}, "_fields": {"id,date,title,link,content"}}
	return c.optimizationOnline(ctx, "https://optimization-online.org/wp-json/wp/v2/posts?"+params.Encode())
}

// Stage 2 is a source of untrusted discovery hints, not an authorization or
// a quotation. Never transmit its query, title, vote or arbitrary URLs.
func clearanceHints(raw []byte, target novelty.CandidateManifest) ([]Candidate, error) {
	var bundle novelty.ClearanceBundle
	if novelty.Decode(raw, &bundle) != nil || bundle.Manifest.Digest() != target.Digest() ||
		bundle.Sweep.SchemaVersion != 2 || bundle.Sweep.ManifestSHA256 != target.Digest() {
		return nil, inputErrorf("invalid or unrelated novelty clearance")
	}
	sources, err := novelty.Canonical(bundle.Sweep.Sources)
	if err != nil || sha256Hex(sources) != bundle.Sweep.EvidenceSHA256 {
		return nil, inputErrorf("novelty evidence digest mismatch")
	}
	var hits []Candidate
	for _, source := range bundle.Sweep.Sources {
		if source.EffectiveStatus != "success" || source.HTTPStatus != http.StatusOK {
			continue
		}
		for _, item := range source.Evidence {
			if !slices.Contains([]string{novelty.Related, novelty.Reference, novelty.Claimed, novelty.OpenStatement}, item.Class) {
				continue
			}
			id := CanonicalizePublicID(item.URL, "")
			hit := Candidate{Registry: "novelty", Title: cleanSingleLine(item.Title), SourceID: id, HasPublicCanonicalID: id != ""}
			if strings.HasPrefix(id, "arxiv:") {
				hit.PDFURL = arxivPDF(id)
			}
			hits = append(hits, hit)
		}
	}
	return hits, nil
}

func (r *research) discover(ctx context.Context, queries []string) []Candidate {
	client := newRegistryClient(r.opts.Transport, r.creds, researchHosts)
	providers := []struct {
		name   string
		search func(context.Context, string) ([]Candidate, error)
	}{
		{"arxiv", client.searchArxiv}, {"openalex", client.searchOpenAlex},
		{"semantic_scholar", client.searchScholar}, {"optimization_online", client.searchWP},
	}
	var hits []Candidate
	for _, provider := range providers {
		for _, query := range queries[:min(len(queries), 4)] {
			if ctx.Err() != nil {
				return hits
			}
			found, err := provider.search(ctx, query)
			if err != nil {
				r.report.FailedRegistries = append(r.report.FailedRegistries, provider.name)
				break // No retries on quota failures.
			}
			for _, hit := range found {
				hits = append(hits, sanitizeCandidate(hit, r.creds))
			}
		}
	}
	return hits
}

// Prefer relevant recent papers and exact clearance matches. Do not splice a
// PDF onto another record on title similarity alone, even for equal titles.
func (r *research) rankRemote(hits, hints []Candidate) []Candidate {
	known := map[string]bool{}
	for _, h := range hints {
		known[h.SourceID] = true
		known[normalizedTitleKey(h.Title)] = true
	}
	delete(known, "")
	score := func(c Candidate) float64 {
		s := ScorePage(RawPage{Text: c.Title}, r.tokens)
		if known[c.SourceID] || known[normalizedTitleKey(c.Title)] {
			s += 4
		}
		if c.Year >= 2024 && c.Year <= 2026 {
			s += 2
		}
		return s
	}
	var out []Candidate
	scores := make(map[string]float64)
	for _, c := range append(hits, hints...) {
		u, err := ValidateRemoteURL(c.PDFURL, AllowedPDFHosts)
		if err == nil && u.RawQuery == "" && u.Fragment == "" && len(c.PDFURL) <= 2048 {
			out = append(out, c)
			scores[c.PDFURL] = max(scores[c.PDFURL], score(c))
		}
	}
	slices.SortStableFunc(out, func(a, b Candidate) int {
		return cmp.Or(cmp.Compare(scores[b.PDFURL], scores[a.PDFURL]), cmp.Compare(b.Year, a.Year), cmp.Compare(a.PDFURL, b.PDFURL))
	})
	return out
}
