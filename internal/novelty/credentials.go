package novelty

import (
	json "encoding/json/v2"
	"errors"
	"net/http"
	"net/url"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"
)

const (
	openAlexEnv = "OPENALEX_API_KEY"
	githubEnv   = "GITHUB_READONLY_TOKEN"
	s2Env       = "SEMANTIC_SCHOLAR_API_KEY"
	alphaEnv    = "ALPHAXIV_TOKEN"
)

var credentialNames = [...]string{openAlexEnv, githubEnv, s2Env, alphaEnv}
var percentByte = regexp.MustCompile(`%[0-9A-Fa-f]{2}`)
var errCredentials = errors.New("invalid registry credentials; use external owner-only 0600 files")

// One immutable snapshot per sweep. Keep even overridden values in the
// redaction set, but never put any of them in a result or environment.
type credentials struct {
	values map[string]string
	redact []string
}

func (c *credentials) set(name, value string) error {
	// Short placeholders would match ordinary text and DOIs during redaction.
	if len(value) < 8 || !utf8.ValidString(value) || strings.ContainsAny(value, `"'`) ||
		strings.IndexFunc(value, func(r rune) bool { return unicode.IsSpace(r) || unicode.IsControl(r) }) >= 0 {
		return errCredentials
	}
	quoted, err := json.Marshal(value)
	if err != nil {
		return errCredentials
	}
	c.values[name] = value
	for _, form := range []string{value, string(quoted[1 : len(quoted)-1]), url.QueryEscape(value), url.PathEscape(value)} {
		// Lowercase the percent triplets only: the credential itself is case-sensitive.
		for _, variant := range []string{form, percentByte.ReplaceAllStringFunc(form, strings.ToLower)} {
			if !slices.Contains(c.redact, variant) {
				c.redact = append(c.redact, variant)
			}
		}
	}
	return nil
}

func (c credentials) matches(text string) bool {
	for _, secret := range c.redact {
		if strings.Contains(text, secret) {
			return true
		}
	}
	return false
}

func (c credentials) contains(text string) bool {
	if c.matches(text) {
		return true
	}
	// Prose may contain literal percent signs. URL fields additionally require
	// successful decoding, even when another component is malformed.
	if len(c.redact) != 0 && strings.Contains(text, "%") {
		plain, err := url.PathUnescape(text)
		if err != nil {
			// A literal '%' elsewhere in prose must not conceal a valid escape.
			plain = percentByte.ReplaceAllStringFunc(text, func(triplet string) string {
				decoded, err := url.PathUnescape(triplet)
				if err != nil {
					return triplet
				}
				return decoded
			})
		}
		return c.matches(plain)
	}
	return false
}

func (c credentials) unsafeURL(link string) bool {
	plain, err := url.PathUnescape(link)
	return err != nil || c.contains(link) || c.contains(plain)
}

func (c credentials) containsSearch(m CandidateManifest) bool {
	return c.contains(m.LeanTypeQuery) || slices.ContainsFunc(m.PublicSearchTerms, c.contains) ||
		slices.ContainsFunc(m.ParentWorkDOIs, c.contains) || slices.ContainsFunc(m.ExplicitGitHubRepos, c.contains)
}

func (c credentials) containsManifest(m CandidateManifest) bool {
	// Inspect raw strings as well as the signed encoding (including nested
	// canonical parameters). JSON escaping can obscure an otherwise exact match.
	fields := []string{m.SchemaVersion, m.ProblemID, m.Title, m.Statement, m.DomainProfile, m.Track,
		m.ExecutionKind, m.TargetDecl, m.ChallengeSHA256, m.EvaluatorID, m.EvaluatorSHA256}
	if slices.ContainsFunc(fields, c.contains) || c.containsSearch(m) {
		return true
	}
	for _, bound := range m.Bounds {
		if c.contains(bound.Direction) || c.contains(bound.Value) {
			return true
		}
	}
	raw, err := Canonical(m)
	return err != nil || c.contains(string(raw))
}

func (c *credentials) parse(raw []byte) error {
	if !utf8.Valid(raw) {
		return errCredentials
	}
	for line := range strings.SplitSeq(string(raw), "\n") {
		if strings.IndexFunc(line, unicode.IsControl) >= 0 {
			return errCredentials
		}
		trimmed := strings.TrimSpace(line)
		if trimmed == "" || strings.HasPrefix(trimmed, "#") {
			continue
		}
		name, value, ok := strings.Cut(line, "=")
		if !ok || !slices.Contains(credentialNames[:], name) || c.values[name] != "" {
			return errCredentials
		}
		if len(value) >= 2 && (value[0] == '\'' || value[0] == '"') && value[0] == value[len(value)-1] {
			value = value[1 : len(value)-1]
		}
		if err := c.set(name, value); err != nil {
			return err
		}
	}
	return nil
}

func readCredential(path string, limit int64) ([]byte, error) {
	abs, err := filepath.Abs(path)
	if err != nil || !external(abs) {
		return nil, errCredentials
	}
	return readFile(abs, limit, true, true)
}

func (s *Sweeper) loadCredentials() (credentials, error) {
	c := credentials{values: make(map[string]string)}
	if s.CredentialsEnv != "" {
		raw, err := readCredential(s.CredentialsEnv, 64<<10)
		if err != nil || c.parse(raw) != nil {
			return credentials{}, errCredentials
		}
	}
	for _, file := range []struct {
		name, path string
		limit      int64
	}{
		{openAlexEnv, s.OpenAlexKeyFile, 512},
		{githubEnv, s.GitHubTokenFile, 8192},
		{s2Env, s.S2KeyFile, 8192},
		{alphaEnv, s.AlphaTokenFile, 8192},
	} {
		if file.path == "" {
			continue
		}
		raw, err := readCredential(file.path, file.limit)
		if err != nil || c.set(file.name, strings.TrimSuffix(string(raw), "\n")) != nil {
			return credentials{}, errCredentials
		}
	}
	return c, nil
}

// RegistryCredentials is a read-only snapshot. No ambient environment values
// are consulted.
type RegistryCredentials struct{ snapshot credentials }

func LoadRegistryCredentials(envPath string) (RegistryCredentials, error) {
	c, err := (&Sweeper{CredentialsEnv: envPath}).loadCredentials()
	return RegistryCredentials{snapshot: c}, err
}

func (RegistryCredentials) String() string        { return "[registry credentials]" }
func (RegistryCredentials) GoString() string      { return "[registry credentials]" }
func (c RegistryCredentials) OpenAlexKey() string { return c.snapshot.values[openAlexEnv] }

// AuthorizeScholar adds the optional search key only to the fixed S2 endpoint.
// The intake client refuses redirects for credentialed requests.
func (c RegistryCredentials) AuthorizeScholar(req *http.Request) {
	if key := c.snapshot.values[s2Env]; key != "" && req.URL.Scheme == "https" &&
		req.URL.Host == "api.semanticscholar.org" && req.URL.Path == "/graph/v1/paper/search" {
		req.Header.Set("X-Api-Key", key)
	}
}

var jsonEscape = regexp.MustCompile(`\\(?:u[dD][89aAbB][0-9a-fA-F]{2}\\u[dD][c-fC-F][0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[/\\])`)

// ContainsSecret also checks JSON escapes embedded inside a larger document
// (even URL fields not retained in the public record). Decode mixed encodings
// without requiring that the surrounding prose itself be valid JSON or a URL.
func (c RegistryCredentials) ContainsSecret(text string) bool {
	if len(c.snapshot.redact) == 0 {
		return false
	}
	for range 4 {
		if c.snapshot.contains(text) {
			return true
		}
		before := text
		if strings.Contains(text, `\`) {
			text = jsonEscape.ReplaceAllStringFunc(text, func(s string) string {
				var decoded string
				if json.Unmarshal([]byte(`"`+s+`"`), &decoded) != nil {
					return s
				}
				return decoded
			})
			if c.snapshot.matches(text) {
				return true
			}
		}
		if strings.Contains(text, "%") {
			text = percentByte.ReplaceAllStringFunc(text, func(s string) string {
				decoded, _ := url.PathUnescape(s)
				return decoded
			})
		}
		if text == before {
			return false
		}
	}
	return c.snapshot.contains(text)
}

// ValidateCredentials checks supplied files without retaining key material.
func (s *Sweeper) ValidateCredentials() error {
	_, err := s.loadCredentials()
	return err
}
