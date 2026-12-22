// Package intake implements Autoresearcher Stage 0 Research Intake:
// DND pre-screening, bounded single-page public registry discovery,
// SSRF-hardened remote OA PDF fetching, symlink/FIFO-safe local PDF ingestion,
// bubblewrap-sandboxed Poppler extraction, deterministic physical-page ranking,
// and parser-verified 01_intake/ artifact materialization.
package intake

import (
	"context"
	"errors"
	"fmt"
	"net/http"
	"net/url"
	"regexp"
	"strings"
	"time"

	"autoresearcher/internal/intake/evidence"
	"autoresearcher/internal/v6/tracks"
)

const (
	DossierSchemaVersion = "ar.stage0_intake_dossier.v1"

	DefaultMaxPDFs        = 5
	MaxPDFsLimit          = evidence.MaxSources
	DefaultMaxPagesPerPDF = 6
	MaxPagesPerPDFLimit   = evidence.MaxPages

	MaxRemotePDFBytes       = 32 << 20 // 32 MiB
	MaxLocalPDFBytes        = 64 << 20 // 64 MiB
	MaxRegistryBodyBytes    = 4 << 20  // 4 MiB
	MaxToolOutputBytes      = 32 << 20 // 32 MiB
	MaxScanPages            = evidence.ScanLimit
	MaxExcerptChars         = 2400
	MaxRegistryHitsPerQuery = 20
	MaxRedirects            = 3

	RegistryRequestTimeout = 15 * time.Second
	PDFDownloadTimeout     = 30 * time.Second
	PerPageExtractTimeout  = 10 * time.Second
	PerPDFExtractTimeout   = 60 * time.Second

	SourceKindRemoteOA = "remote_oa"
	SourceKindLocalPDF = "local_pdf"
)

var (
	// ErrInput marks caller input, credential, local-PDF, immutability, or DND policy errors (CLI exit 2).
	ErrInput = errors.New("stage 0 intake input or policy error")
	// ErrDNDBlocked marks a Do-Not-Duplicate policy block (wraps ErrInput -> CLI exit 2).
	ErrDNDBlocked = fmt.Errorf("%w: blocked by Do-Not-Duplicate registry", ErrInput)
	// ErrImmutableRunDir marks a run directory that already has problem.json or post-intake stages (wraps ErrInput -> CLI exit 2).
	ErrImmutableRunDir = fmt.Errorf("%w: run directory is immutable or already initialized", ErrInput)
	// ErrNoSources marks an operational failure where zero sources were ingested (CLI exit 1).
	ErrNoSources = errors.New("zero sources ingested")
)

func inputErrorf(format string, args ...any) error {
	return fmt.Errorf("%w: "+format, append([]any{ErrInput}, args...)...)
}

// Options configures a Stage 0 research intake run.
type Options struct {
	Topic            string
	Queries          []string
	RunDir           string
	RepoRoot         string
	CredentialsEnv   string
	LocalPDFs        []string
	LocalIDs         []string
	MaxPDFs          int
	MaxPagesPerPDF   int
	OfflineLocalOnly bool
	Private          bool
	WriteStarter     bool

	// Optional test hooks; production defaults are used when nil.
	Transport http.RoundTripper
	Extractor PDFExtractor
	Now       func() time.Time
}

// PDFExtractor extracts text per 1-indexed physical page from verified PDF bytes.
type PDFExtractor interface {
	ExtractPages(ctx context.Context, pdfBytes []byte, maxScanPages int) (totalPages int, pages []RawPage, err error)
}

// RawPage holds extracted text for a single 1-indexed physical PDF page.
type RawPage struct {
	PhysicalPage int
	Text         string
}

// PageExcerpt holds a ranked physical-page excerpt for rendering source_extracts.md.
type PageExcerpt struct {
	PhysicalPage int
	Score        float64
	Text         string
}

// KeyStatement records a structured theorem/lemma/definition heading on a verified physical page.
type KeyStatement struct {
	PhysicalPage int    `json:"physical_page"`
	Kind         string `json:"kind"`
	Heading      string `json:"heading"`
}

// Candidate represents a deduplicated discovery record from public academic registries.
type Candidate struct {
	SourceID             string   `json:"source_id"`
	HasPublicCanonicalID bool     `json:"has_public_canonical_id"`
	Title                string   `json:"title"`
	Authors              []string `json:"authors,omitempty"`
	Year                 int      `json:"year,omitempty"`
	Registry             string   `json:"registry"`
	PDFURL               string   `json:"pdf_url,omitempty"`
	LandingURL           string   `json:"landing_url,omitempty"`
}

// IngestedSource records one verified PDF source (remote OA or local PDF) in intake_dossier.json.
type IngestedSource struct {
	SourceID             string         `json:"source_id"`
	HasPublicCanonicalID bool           `json:"has_public_canonical_id"`
	Title                string         `json:"title"`
	Year                 int            `json:"year,omitempty"`
	SourceKind           string         `json:"source_kind"`
	SourcePDFSHA256      string         `json:"source_pdf_sha256"`
	TotalPhysicalPages   int            `json:"total_physical_pages"`
	ScanTruncated        bool           `json:"scan_truncated"`
	VerifiedPages        []int          `json:"verified_pages"`
	KeyStatements        []KeyStatement `json:"key_statements"`
	ExcerptCharCount     int            `json:"excerpt_char_count"`

	excerpts []PageExcerpt
}

// RegistryError records a non-fatal per-registry discovery failure.
type RegistryError struct {
	Registry string `json:"registry"`
	Query    string `json:"query,omitempty"`
	Error    string `json:"error"`
}

// FetchError records a non-fatal per-PDF remote download failure.
type FetchError struct {
	SourceID string `json:"source_id,omitempty"`
	URL      string `json:"url,omitempty"`
	Error    string `json:"error"`
}

// Dossier is serialized to 01_intake/intake_dossier.json (ar.stage0_intake_dossier.v1).
type Dossier struct {
	SchemaVersion        string            `json:"schema_version"`
	GeneratedUTC         string            `json:"generated_utc"`
	Topic                string            `json:"topic"`
	Queries              []string          `json:"queries"`
	RegistriesQueried    []string          `json:"registries_queried"`
	RegistryErrors       []RegistryError   `json:"registry_errors"`
	FetchErrors          []FetchError      `json:"fetch_errors"`
	DNDHits              []tracks.DNDMatch `json:"dnd_hits"`
	Candidates           []Candidate       `json:"candidates"`
	IngestedSources      []IngestedSource  `json:"ingested_sources"`
	SourceExtractsSHA256 string            `json:"source_extracts_sha256"`
	PrivateSourcesUsed   bool              `json:"private_sources_used"`
}

// Result summarizes the materialized Stage 0 artifacts.
type Result struct {
	Dossier            Dossier
	RunDir             string
	ExtractsPath       string
	DossierPath        string
	ProblemDraftPath   string
	ChallengeDraftPath string
	StarterWritten     bool
}

var (
	doiPattern     = regexp.MustCompile(`^10\.[0-9]{4,9}/[^\s?#\\{}]+$`)
	arxivPattern   = regexp.MustCompile(`^(?:[0-9]{4}\.[0-9]{4,5}|[a-z][a-z0-9.\-]*/[0-9]{7})(?:v[1-9][0-9]*)?$`)
	mathnetPattern = regexp.MustCompile(`^[a-z][a-z0-9_]*(?:/)?[0-9]+$`)
)

// ValidateLocalID validates an explicit --local-id against the exact public
// doi:/arxiv:/mathnet: canonical grammar accepted by paper.ParseSourceExtracts.
// Rejects whitespace, control characters, non-ASCII, trailing punctuation stripped
// by ParseSourceExtracts, and unbalanced parentheses.
func ValidateLocalID(raw string) (string, error) {
	if raw == "" {
		return "", inputErrorf("empty --local-id")
	}
	for i := 0; i < len(raw); i++ {
		b := raw[i]
		if b < 0x21 || b > 0x7e {
			return "", inputErrorf("invalid --local-id: must be single-line printable ASCII without whitespace or control characters")
		}
	}
	if strings.ContainsAny(raw, ",;`*]") {
		return "", inputErrorf("invalid --local-id: contains forbidden punctuation")
	}
	if strings.HasSuffix(raw, ".") {
		return "", inputErrorf("invalid --local-id: trailing period not allowed")
	}
	if strings.Count(raw, ")") > strings.Count(raw, "(") {
		return "", inputErrorf("invalid --local-id: unbalanced closing parenthesis")
	}
	lower := strings.ToLower(raw)
	prefix, body, ok := strings.Cut(lower, ":")
	if !ok || body == "" {
		return "", inputErrorf("invalid --local-id: must begin with doi:, arxiv:, or mathnet:")
	}
	switch prefix {
	case "doi":
		if !doiPattern.MatchString(body) {
			return "", inputErrorf("invalid --local-id DOI syntax")
		}
		for component := range strings.SplitSeq(body, "/") {
			if component == "" || component == "." || component == ".." {
				return "", inputErrorf("invalid --local-id DOI path component")
			}
		}
		return "doi:" + body, nil
	case "arxiv":
		if !arxivPattern.MatchString(body) {
			return "", inputErrorf("invalid --local-id arXiv syntax")
		}
		return "arxiv:" + body, nil
	case "mathnet":
		if !mathnetPattern.MatchString(body) {
			return "", inputErrorf("invalid --local-id Math-Net.Ru syntax")
		}
		return "mathnet:" + body, nil
	default:
		return "", inputErrorf("invalid --local-id prefix %q: expected doi:, arxiv:, or mathnet:", prefix)
	}
}

// CanonicalizePublicID normalizes raw registry identifiers or canonical URLs into
// a doi:, arxiv:, or mathnet: ID accepted by paper.ParseSourceExtracts.
// Returns "" if the input is not a valid ParseSourceExtracts-compatible public ID.
func CanonicalizePublicID(raw, hint string) string {
	s := strings.ToLower(strings.TrimSpace(raw))
	if s == "" {
		return ""
	}
	for _, prefix := range []string{"doi:", "arxiv:", "mathnet:", "math-net:"} {
		if strings.HasPrefix(s, prefix) {
			kind := strings.ReplaceAll(strings.TrimSuffix(prefix, ":"), "-", "")
			if hint != "" && hint != kind {
				return ""
			}
			hint = kind
			s = strings.TrimSpace(strings.TrimPrefix(s, prefix))
			break
		}
	}
	if strings.HasPrefix(s, "https://") || strings.HasPrefix(s, "http://") {
		u, err := url.Parse(s)
		if err != nil || u.User != nil || u.RawQuery != "" || u.Fragment != "" {
			return ""
		}
		p := strings.TrimPrefix(u.Path, "/")
		switch strings.ToLower(u.Hostname()) {
		case "doi.org", "dx.doi.org":
			if hint != "" && hint != "doi" {
				return ""
			}
			hint = "doi"
			s = p
		case "arxiv.org", "www.arxiv.org", "export.arxiv.org":
			if (hint != "" && hint != "arxiv") || !(strings.HasPrefix(p, "abs/") || strings.HasPrefix(p, "pdf/")) {
				return ""
			}
			hint = "arxiv"
			s = strings.TrimSuffix(p[4:], ".pdf")
		case "mathnet.ru", "www.mathnet.ru":
			if hint != "" && hint != "mathnet" {
				return ""
			}
			hint = "mathnet"
			s = strings.TrimPrefix(strings.TrimPrefix(p, "eng/"), "rus/")
		default:
			return ""
		}
	}
	var candidate string
	switch {
	case (hint == "" || hint == "doi") && doiPattern.MatchString(s):
		candidate = "doi:" + s
	case (hint == "" || hint == "arxiv") && arxivPattern.MatchString(s):
		candidate = "arxiv:" + s
	case (hint == "" || hint == "mathnet") && mathnetPattern.MatchString(s):
		candidate = "mathnet:" + s
	default:
		return ""
	}
	validated, err := ValidateLocalID(candidate)
	if err != nil {
		return ""
	}
	return validated
}

// Validate checks all Stage 0 options fail-closed, returning ErrInput on any violation.
func (o Options) Validate() error {
	if strings.TrimSpace(o.Topic) == "" {
		return inputErrorf("--topic must be non-empty")
	}
	if strings.TrimSpace(o.RunDir) == "" {
		return inputErrorf("--run-dir must be non-empty")
	}
	if o.MaxPDFs < 1 || o.MaxPDFs > MaxPDFsLimit {
		return inputErrorf("--max-pdfs must be between 1 and %d", MaxPDFsLimit)
	}
	if o.MaxPagesPerPDF < 1 || o.MaxPagesPerPDF > MaxPagesPerPDFLimit {
		return inputErrorf("--max-pages-per-pdf must be between 1 and %d", MaxPagesPerPDFLimit)
	}
	for i, q := range o.Queries {
		if strings.TrimSpace(q) == "" {
			return inputErrorf("--query #%d must not be empty or whitespace-only", i+1)
		}
	}
	for i, p := range o.LocalPDFs {
		if strings.TrimSpace(p) == "" {
			return inputErrorf("--local-pdf #%d must not be empty", i+1)
		}
	}
	if o.OfflineLocalOnly {
		if len(o.LocalPDFs) == 0 {
			return inputErrorf("--offline-local-only requires at least one --local-pdf")
		}
	} else if len(o.Queries) == 0 && len(o.LocalPDFs) == 0 {
		return inputErrorf("at least one --query or --local-pdf is required")
	}
	if len(o.LocalIDs) != 0 && len(o.LocalIDs) != len(o.LocalPDFs) {
		return inputErrorf("--local-id count (%d) must be 0 or match --local-pdf count (%d)", len(o.LocalIDs), len(o.LocalPDFs))
	}
	if len(o.LocalPDFs) > o.MaxPDFs {
		return inputErrorf("number of --local-pdf inputs (%d) exceeds --max-pdfs (%d)", len(o.LocalPDFs), o.MaxPDFs)
	}
	seenLocalIDs := make(map[string]bool, len(o.LocalIDs))
	for _, rawID := range o.LocalIDs {
		canon, err := ValidateLocalID(rawID)
		if err != nil {
			return err
		}
		if seenLocalIDs[canon] {
			return inputErrorf("duplicate --local-id %q", canon)
		}
		seenLocalIDs[canon] = true
	}
	return nil
}
