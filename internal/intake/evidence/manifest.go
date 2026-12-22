// Package evidence is the Stage 0 wire contract shared by the producer,
// admission and the proof controller. It never opens a PDF or follows a URL.
package evidence

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"
	"net/url"
	"regexp"
	"slices"
	"strings"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
)

const (
	Path        = "01_intake/source_manifest.json"
	Schema      = "ar.source_manifest.v1"
	Policy      = "DATA_ONLY"
	Header      = "# Stage 0 research — DATA_ONLY\n"
	RecordKey   = "records_sha256: "
	HeaderBytes = len(Header) + len(RecordKey) + 64 + 1
	MaxBytes    = 24_000 // UTF-8, including all Markdown and provenance
	MaxManifest = 256 << 10
	MaxQuote    = 900
	MaxQuotes   = 32
	MaxSources  = 20
	MaxAuthors  = 64
	MinYear     = 1800
	MaxYear     = 2200
	MaxPages    = 20
	ScanLimit   = 200
)

type Manifest struct {
	SchemaVersion        string   `json:"schema_version"`
	Policy               string   `json:"policy"`
	PrivateSourcesUsed   bool     `json:"private_sources_used"`
	ProblemSHA256        string   `json:"problem_sha256"`
	ClearanceSHA256      string   `json:"novelty_clearance_sha256,omitempty"`
	SourceExtractsSHA256 string   `json:"source_extracts_sha256"`
	Sources              []Source `json:"sources"`
}

type Source struct {
	CanonicalID        string   `json:"canonical_id,omitempty"`
	Registry           string   `json:"registry"`
	PDFURL             string   `json:"pdf_url,omitempty"`
	Title              string   `json:"title,omitempty"`
	Authors            []string `json:"authors"`
	Year               int      `json:"year,omitzero"`
	SourcePDFSHA256    string   `json:"source_pdf_sha256"`
	TotalPhysicalPages int      `json:"total_physical_pages"`
	VerifiedPages      []int    `json:"verified_pages"`
	Quotes             []Quote  `json:"quotes"`
}

type Quote struct {
	PhysicalPage  int    `json:"physical_page"`
	Kind          string `json:"kind"`
	EvidenceQuote string `json:"evidence_quote"`
}

var (
	digestPattern = regexp.MustCompile(`^[0-9a-f]{64}$`)
	canonicalID   = regexp.MustCompile(`^(doi:10\.[0-9]{4,9}/[a-z0-9._():+/-]+|arxiv:([0-9]{4}\.[0-9]{4,5}|[a-z][a-z0-9.-]*/[0-9]{7})(v[1-9][0-9]*)?|mathnet:[a-z][a-z0-9_]*/?[0-9]+)$`)
	ErrInvalid    = errors.New("invalid Stage 0 source evidence")
)

func Digest(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }

// Block deliberately has NO subheadings between the identifier and the
// quotations: C1 starts a new source at every heading. A blank line separates
// the C0 binding from any bibliographic mentions inside the quotations.
func (s Source) Block() string {
	var b strings.Builder
	b.WriteString("\n## Source\n")
	if s.CanonicalID != "" {
		fmt.Fprintf(&b, "canonical_id: %s\n", s.CanonicalID)
	} else {
		fmt.Fprintf(&b, "local_source_id: pdf:%s\n", s.SourcePDFSHA256)
	}
	fmt.Fprintf(&b, "source_pdf_sha256: %s\nverified_pages: %s\n\n", s.SourcePDFSHA256, pageList(s.VerifiedPages))
	if s.Title != "" {
		fmt.Fprintf(&b, "> title: %s\n", s.Title)
	}
	if len(s.Authors) != 0 {
		fmt.Fprintf(&b, "> authors: %s\n", strings.Join(s.Authors, "; "))
	}
	if s.Year != 0 {
		fmt.Fprintf(&b, "> year: %d\n", s.Year)
	}
	for _, q := range s.Quotes {
		fmt.Fprintf(&b, "> [p. %d] %s: %s\n", q.PhysicalPage, q.Kind, q.EvidenceQuote)
	}
	return b.String()
}

func pageList(pages []int) string {
	return strings.ReplaceAll(fmt.Sprint(pages), " ", ", ")
}

func (m Manifest) Markdown() []byte {
	// Bind also the provenance not shown to the model (e.g. the OA URL).
	// Exclude the derived digest to avoid a circular reference.
	m.SourceExtractsSHA256 = ""
	raw, err := novelty.Canonical(m)
	if err != nil {
		return nil
	}
	var b strings.Builder
	fmt.Fprintf(&b, "%s%s%s\n", Header, RecordKey, Digest(raw))
	for _, s := range m.Sources {
		b.WriteString(s.Block())
	}
	return []byte(b.String())
}

// PDFHosts is shared by discovery, the pinned HTTP transport and replay.
func PDFHosts() []string {
	return []string{
		"arxiv.org", "export.arxiv.org", "www.mathnet.ru", "mathnet.ru",
		"optimization-online.org", "proceedings.mlr.press", "openreview.net", "hal.science",
		"epubs.siam.org", "link.springer.com", "static-content.springer.com",
	}
}

func (s Source) validOrigin() bool {
	if s.Registry == "local_pdf" {
		return s.PDFURL == ""
	}
	if !slices.Contains([]string{"arxiv", "openalex", "semantic_scholar", "optimization_online", "novelty"}, s.Registry) {
		return false
	}
	u, err := url.Parse(s.PDFURL)
	return err == nil && u.Scheme == "https" && slices.Contains(PDFHosts(), strings.ToLower(u.Hostname())) &&
		(u.Port() == "" || u.Port() == "443") && u.User == nil && u.RawQuery == "" && u.Fragment == "" && len(s.PDFURL) <= 2048
}

func (s Source) validMetadata() bool {
	badAuthor := func(a string) bool { return !Safe(a) }
	return (s.Title == "" || Safe(s.Title)) && (s.Year == 0 || s.Year >= MinYear && s.Year <= MaxYear) &&
		len(s.Authors) <= MaxAuthors && !slices.ContainsFunc(s.Authors, badAuthor)
}

// ValidCanonicalID reports whether id is a public identifier in manifest form.
func ValidCanonicalID(id string) bool {
	return len(id) <= 256 && canonicalID.MatchString(id) && !strings.HasSuffix(id, ".")
}

func (s Source) valid() bool {
	if s.CanonicalID != "" && !ValidCanonicalID(s.CanonicalID) {
		return false
	}
	return digestPattern.MatchString(s.SourcePDFSHA256) && s.validMetadata() && s.validOrigin() && s.validQuotes()
}

func (s Source) validQuotes() bool {
	if len(s.Quotes) == 0 || len(s.Quotes) > MaxQuotes || len(s.VerifiedPages) > MaxPages {
		return false
	}
	var pages []int
	seen := map[string]bool{}
	for _, q := range s.Quotes {
		if q.PhysicalPage < 1 || q.PhysicalPage > min(s.TotalPhysicalPages, ScanLimit) || seen[q.EvidenceQuote] || !q.valid() {
			return false
		}
		seen[q.EvidenceQuote] = true
		pages = append(pages, q.PhysicalPage)
	}
	slices.Sort(pages)
	return slices.Equal(slices.Compact(pages), s.VerifiedPages)
}

func (q Quote) valid() bool {
	return Safe(q.EvidenceQuote) && len(strings.Fields(q.EvidenceQuote)) >= 3 && q.Kind != "" && q.Kind == Kind(q.EvidenceQuote)
}

func (m Manifest) validSources() bool {
	if len(m.Sources) == 0 || len(m.Sources) > MaxSources {
		return false
	}
	ids, hashes := map[string]bool{}, map[string]bool{}
	for _, s := range m.Sources {
		if !s.valid() || s.Registry == "local_pdf" && !m.PrivateSourcesUsed || s.CanonicalID != "" && ids[s.CanonicalID] || hashes[s.SourcePDFSHA256] {
			return false
		}
		ids[s.CanonicalID], hashes[s.SourcePDFSHA256] = true, true
	}
	return true
}

func (m Manifest) matches(problem, markdown []byte) bool {
	return m.SchemaVersion == Schema && m.Policy == Policy && len(problem) != 0 && m.ProblemSHA256 == Digest(problem) &&
		(m.ClearanceSHA256 == "" || digestPattern.MatchString(m.ClearanceSHA256)) && m.SourceExtractsSHA256 == Digest(markdown)
}

// Check re-renders the entire view, not just its digest. A changed quotation,
// borrowed page or extra paragraph cannot pass by updating a single hash.
// A nil manifest denotes a legacy, manually frozen intake, not an empty file.
func Check(problem, manifest, markdown []byte) error {
	if !utf8.Valid(markdown) || len(bytes.TrimSpace(markdown)) == 0 {
		return ErrInvalid
	}
	if manifest == nil {
		return checkLegacy(markdown)
	}
	var m Manifest
	if len(manifest) > MaxManifest || len(markdown) > MaxBytes || novelty.Decode(manifest, &m) != nil ||
		!m.matches(problem, markdown) || !m.validSources() || !bytes.Equal(m.Markdown(), markdown) {
		return ErrInvalid
	}
	return nil
}
