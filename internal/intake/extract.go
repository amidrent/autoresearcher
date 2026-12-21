package intake

import (
	"cmp"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"
)

const redactedPathPlaceholder = "<redacted-path>"

var (
	primaryMathMarkers = map[string]float64{
		"theorem":     3.0,
		"lemma":       3.0,
		"proposition": 3.0,
		"теорема":     3.0,
		"лемма":       3.0,
		"утверждение": 3.0,
	}
	secondaryMathMarkers = map[string]float64{
		"corollary":      1.5,
		"proof":          1.5,
		"definition":     1.5,
		"algorithm":      1.5,
		"следствие":      1.5,
		"доказательство": 1.5,
		"определение":    1.5,
		"алгоритм":       1.5,
	}

	keyStatementRe       = regexp.MustCompile(`(?i)^\s*(Theorem|Lemma|Proposition|Corollary|Proof|Definition|Algorithm|Теорема|Лемма|Утверждение|Следствие|Доказательство|Определение|Алгоритм)(?:\s+[0-9A-Za-zА-Яа-яЁё.()\-]+)?(?:\s*[:.\-—–]|\s*\(|$)`)
	multiBlankRe         = regexp.MustCompile(`\n{3,}`)
	knownPathExtPattern  = `(?:pdf|tex|lean|md|docx|doc|txt|rtf|odt|bib|csv|json|yaml|yml|py|go|rs|ps|dvi|eps|png|jpg|jpeg|svg|zip|tar|gz)`
	extPathSegBody       = `(?:[^\r\n"'<>` + "`" + `|;:.?!]|\.[^ \t\r\n"'<>` + "`" + `|;:.?!])`
	unixHomeExtPathRe    = regexp.MustCompile(`/(?:home|Users)/[^/\s"'<>` + "`" + `|;]+/` + extPathSegBody + `*?\.(?i:` + knownPathExtPattern + `)\b`)
	unixHomePathRe       = regexp.MustCompile(`/(?:home|Users)/[^\s"'<>` + "`" + `|;,()\[\]{}]+`)
	windowsUserExtPathRe = regexp.MustCompile(`(?i)[A-Z]:[/\\]Users[/\\][^/\\\s"'<>` + "`" + `|;]+[/\\]` + extPathSegBody + `*?\.(?:` + knownPathExtPattern + `)\b`)
	windowsUserPathRe    = regexp.MustCompile(`(?i)[A-Z]:[/\\]Users[/\\][^\s"'<>` + "`" + `|;,()\[\]{}]+`)
)

type localPathScrubber struct {
	absFullPaths  []string
	relFullPaths  []string
	absParentDirs []string
	relParentDirs []string
	basenames     []string
}

func isRootDir(dir string) bool {
	if dir == "" || dir == "." || dir == ".." {
		return true
	}
	cleaned := filepath.Clean(dir)
	return cleaned == "." || cleaned == ".." || filepath.Dir(cleaned) == cleaned
}

func hasPathSep(p string) bool {
	return strings.ContainsAny(p, "/\\")
}

func isWordRune(r rune) bool {
	return unicode.IsLetter(r) || unicode.IsDigit(r) || r == '_'
}

func replaceBounded(text, needle, replacement string, leftNonWord, rightNonWord, rightPathSep bool) string {
	if needle == "" || !strings.Contains(text, needle) {
		return text
	}
	var b strings.Builder
	b.Grow(len(text))
	pos := 0
	for {
		idx := strings.Index(text[pos:], needle)
		if idx < 0 {
			b.WriteString(text[pos:])
			break
		}
		start := pos + idx
		end := start + len(needle)

		ok := true
		if leftNonWord && start > 0 {
			r, _ := utf8.DecodeLastRuneInString(text[:start])
			if isWordRune(r) {
				ok = false
			}
		}
		if ok && rightPathSep {
			if end >= len(text) || (text[end] != '/' && text[end] != '\\') {
				ok = false
			}
		}
		if ok && rightNonWord && end < len(text) {
			r, _ := utf8.DecodeRuneInString(text[end:])
			if isWordRune(r) {
				ok = false
			}
		}

		if !ok {
			_, size := utf8.DecodeRuneInString(text[start:])
			if size <= 0 {
				size = 1
			}
			b.WriteString(text[pos : start+size])
			pos = start + size
			continue
		}
		b.WriteString(text[pos:start])
		b.WriteString(replacement)
		pos = end
	}
	return b.String()
}

func isNonTrivialBasename(base string) bool {
	if base == "" || base == "." || base == ".." || base == "/" {
		return false
	}
	return strings.Contains(base, ".") || strings.ContainsAny(base, "_-") || len(base) >= 8
}

func dedupLongestFirst(items []string) []string {
	seen := make(map[string]bool, len(items))
	out := make([]string, 0, len(items))
	for _, s := range items {
		if s == "" || seen[s] {
			continue
		}
		seen[s] = true
		out = append(out, s)
	}
	slices.SortFunc(out, func(a, b string) int {
		if len(a) != len(b) {
			return cmp.Compare(len(b), len(a))
		}
		return cmp.Compare(a, b)
	})
	return out
}

func newLocalPathScrubber(localPDFPaths []string) *localPathScrubber {
	var absFullPaths, relFullPaths, absParentDirs, relParentDirs, basenames []string
	addPathVariant := func(v string) {
		v = strings.TrimSpace(v)
		if v == "" {
			return
		}
		if filepath.IsAbs(v) {
			absFullPaths = append(absFullPaths, v)
		} else {
			relFullPaths = append(relFullPaths, v)
		}
		if dir := filepath.Dir(v); !isRootDir(dir) {
			if filepath.IsAbs(dir) && hasPathSep(dir) {
				absParentDirs = append(absParentDirs, dir)
			} else if !filepath.IsAbs(dir) {
				// Never add bare relative parent directories (e.g. "opt") as unrestricted
				// substring replacements; keep them strictly path-separator-bounded.
				relParentDirs = append(relParentDirs, dir)
			}
		}
		if base := filepath.Base(v); isNonTrivialBasename(base) {
			basenames = append(basenames, base)
		}
	}
	for _, raw := range localPDFPaths {
		raw = strings.TrimSpace(raw)
		if raw == "" {
			continue
		}
		addPathVariant(raw)
		addPathVariant(filepath.Clean(raw))
		if abs, err := filepath.Abs(raw); err == nil {
			addPathVariant(abs)
		}
		if real, err := filepath.EvalSymlinks(raw); err == nil {
			addPathVariant(real)
		}
	}
	return &localPathScrubber{
		absFullPaths:  dedupLongestFirst(absFullPaths),
		relFullPaths:  dedupLongestFirst(relFullPaths),
		absParentDirs: dedupLongestFirst(absParentDirs),
		relParentDirs: dedupLongestFirst(relParentDirs),
		basenames:     dedupLongestFirst(basenames),
	}
}

func replacePathMatches(s string, re *regexp.Regexp) string {
	return re.ReplaceAllStringFunc(s, func(match string) string {
		trimmed := strings.TrimRight(match, ".,;:!? \t")
		suffix := match[len(trimmed):]
		if trimmed == "" {
			return match
		}
		return redactedPathPlaceholder + suffix
	})
}

func scrubGenericHostPaths(text string) string {
	s := replacePathMatches(text, unixHomeExtPathRe)
	s = replacePathMatches(s, windowsUserExtPathRe)
	s = replacePathMatches(s, unixHomePathRe)
	s = replacePathMatches(s, windowsUserPathRe)
	return s
}

func (sc *localPathScrubber) Scrub(text string) string {
	s := text
	if sc != nil {
		for _, p := range sc.absFullPaths {
			s = strings.ReplaceAll(s, p, redactedPathPlaceholder)
		}
		for _, p := range sc.relFullPaths {
			s = replaceBounded(s, p, redactedPathPlaceholder, true, false, false)
		}
	}
	s = scrubGenericHostPaths(s)
	if sc != nil {
		for _, d := range sc.absParentDirs {
			s = replaceBounded(s, d, redactedPathPlaceholder, false, true, false)
		}
		for _, d := range sc.relParentDirs {
			s = replaceBounded(s, d, redactedPathPlaceholder, true, false, true)
		}
		for _, b := range sc.basenames {
			s = replaceBounded(s, b, redactedPathPlaceholder, true, true, false)
		}
	}
	return s
}

// ScrubLocalPaths replaces explicit --local-pdf paths, parent directories,
// non-trivial basenames, and generic Unix/macOS/Windows user home-directory
// paths with <redacted-path>.
func ScrubLocalPaths(text string, localPDFPaths []string) string {
	return newLocalPathScrubber(localPDFPaths).Scrub(text)
}

func scrubPagesLocalPaths(pages []RawPage, sc *localPathScrubber) []RawPage {
	out := make([]RawPage, len(pages))
	for i, p := range pages {
		out[i] = RawPage{
			PhysicalPage: p.PhysicalPage,
			Text:         sc.Scrub(p.Text),
		}
	}
	return out
}

// QueryTokens extracts deterministic lowercase Unicode tokens (length >= 2) from
// search queries for local physical-page TF ranking.
func QueryTokens(queries []string) []string {
	seen := map[string]bool{}
	var tokens []string
	for _, q := range queries {
		for _, w := range tokenizeWords(q) {
			if utf8.RuneCountInString(w) < 2 || seen[w] {
				continue
			}
			seen[w] = true
			tokens = append(tokens, w)
		}
	}
	return tokens
}

func tokenizeWords(text string) []string {
	return strings.FieldsFunc(strings.ToLower(text), func(r rune) bool {
		return !unicode.IsLetter(r) && !unicode.IsDigit(r)
	})
}

// ScorePage deterministically scores a physical PDF page using query-term TF
// plus EN/RU mathematical signal density.
func ScorePage(page RawPage, queryTokens []string) float64 {
	words := tokenizeWords(page.Text)
	if len(words) == 0 {
		if page.PhysicalPage == 1 {
			return 0.1
		}
		return 0
	}
	tf := make(map[string]int, len(words))
	for _, w := range words {
		tf[w]++
	}

	score := 0.0
	for _, qt := range queryTokens {
		if cnt := tf[qt]; cnt > 0 {
			score += float64(min(cnt, 5)) * 2.0
		}
	}

	primaryHits := 0
	for marker, weight := range primaryMathMarkers {
		if cnt := tf[marker]; cnt > 0 {
			take := min(cnt, max(0, 6-primaryHits))
			primaryHits += take
			score += float64(take) * weight
		}
	}
	secondaryHits := 0
	for marker, weight := range secondaryMathMarkers {
		if cnt := tf[marker]; cnt > 0 {
			take := min(cnt, max(0, 6-secondaryHits))
			secondaryHits += take
			score += float64(take) * weight
		}
	}

	if len(strings.TrimSpace(page.Text)) >= 100 {
		score += 0.5
	}
	if page.PhysicalPage == 1 {
		score += 0.25
	}
	return score
}

// CleanPageText normalizes complete page text and scrubs generic host paths
// without applying excerpt truncation.
func CleanPageText(raw string) string {
	s := strings.ReplaceAll(raw, "\r\n", "\n")
	s = strings.ReplaceAll(s, "\r", "\n")
	var b strings.Builder
	b.Grow(len(s))
	for _, r := range s {
		if r == '\n' || r == '\t' || (!unicode.IsControl(r) && r != utf8.RuneError) {
			b.WriteRune(r)
		}
	}
	lines := strings.Split(b.String(), "\n")
	for i, line := range lines {
		lines[i] = strings.TrimRightFunc(line, unicode.IsSpace)
	}
	cleaned := strings.TrimSpace(multiBlankRe.ReplaceAllString(strings.Join(lines, "\n"), "\n\n"))
	return scrubGenericHostPaths(cleaned)
}

// CleanExcerpt normalizes page text into a verbatim contiguous excerpt capped at maxChars runes.
func CleanExcerpt(raw string, maxChars int) string {
	if maxChars <= 0 {
		maxChars = MaxExcerptChars
	}
	return TruncateRunes(CleanPageText(raw), maxChars)
}

// TruncateRunes truncates s to at most maxRunes UTF-8 runes, preferring a nearby
// whitespace boundary when available.
func TruncateRunes(s string, maxRunes int) string {
	if maxRunes <= 0 {
		return ""
	}
	if utf8.RuneCountInString(s) <= maxRunes {
		return s
	}
	count := 0
	lastSpace := -1
	for i, r := range s {
		if count == maxRunes {
			if lastSpace > 0 && count-utf8.RuneCountInString(s[:lastSpace]) <= 40 {
				return strings.TrimSpace(s[:lastSpace])
			}
			return strings.TrimSpace(s[:i])
		}
		if unicode.IsSpace(r) {
			lastSpace = i
		}
		count++
	}
	return s
}

func canonicalStatementKind(raw string) string {
	switch strings.ToLower(strings.TrimSpace(raw)) {
	case "theorem":
		return "Theorem"
	case "lemma":
		return "Lemma"
	case "proposition":
		return "Proposition"
	case "corollary":
		return "Corollary"
	case "proof":
		return "Proof"
	case "definition":
		return "Definition"
	case "algorithm":
		return "Algorithm"
	case "теорема":
		return "Теорема"
	case "лемма":
		return "Лемма"
	case "утверждение":
		return "Утверждение"
	case "следствие":
		return "Следствие"
	case "доказательство":
		return "Доказательство"
	case "определение":
		return "Определение"
	case "алгоритм":
		return "Алгоритм"
	default:
		return strings.TrimSpace(raw)
	}
}

// ExtractKeyStatements scans selected physical pages for EN/RU mathematical
// theorem/lemma/definition/algorithm/proof headings.
func ExtractKeyStatements(excerpts []PageExcerpt, maxStatements int) []KeyStatement {
	if maxStatements <= 0 {
		maxStatements = 12
	}
	out := []KeyStatement{}
	seen := map[string]bool{}
	for _, ex := range excerpts {
		for line := range strings.SplitSeq(ex.Text, "\n") {
			trimmed := strings.TrimSpace(line)
			if trimmed == "" {
				continue
			}
			m := keyStatementRe.FindStringSubmatch(trimmed)
			if m == nil {
				continue
			}
			heading := TruncateRunes(strings.Join(strings.Fields(trimmed), " "), 200)
			key := strings.ToLower(heading)
			if seen[key] {
				continue
			}
			seen[key] = true
			out = append(out, KeyStatement{
				PhysicalPage: ex.PhysicalPage,
				Kind:         canonicalStatementKind(m[1]),
				Heading:      heading,
			})
			if len(out) >= maxStatements {
				return out
			}
		}
	}
	return out
}

// SelectAndExtractPages ranks scanned physical pages deterministically, chooses
// the top <= maxPagesPerPDF pages sorted strictly ascending by physical page
// number, and returns verified pages, bounded verbatim excerpts, key statements,
// and total excerpt character count.
func SelectAndExtractPages(pages []RawPage, queryTokens []string, maxPagesPerPDF int) ([]int, []PageExcerpt, []KeyStatement, int) {
	if len(pages) == 0 {
		return []int{}, []PageExcerpt{}, []KeyStatement{}, 0
	}
	if maxPagesPerPDF < 1 {
		maxPagesPerPDF = DefaultMaxPagesPerPDF
	}
	if maxPagesPerPDF > MaxPagesPerPDFLimit {
		maxPagesPerPDF = MaxPagesPerPDFLimit
	}

	type scored struct {
		page     RawPage
		fullText string
		score    float64
	}
	ranked := make([]scored, 0, len(pages))
	for _, p := range pages {
		if p.PhysicalPage < 1 {
			continue
		}
		fullText := CleanPageText(p.Text)
		if fullText == "" {
			// Skip empty/whitespace-only (image-only) physical pages so we never
			// fabricate verified_pages or excerpt_char_count.
			continue
		}
		ranked = append(ranked, scored{
			page:     p,
			fullText: fullText,
			score:    ScorePage(RawPage{PhysicalPage: p.PhysicalPage, Text: fullText}, queryTokens),
		})
	}
	if len(ranked) == 0 {
		return []int{}, []PageExcerpt{}, []KeyStatement{}, 0
	}

	// Sort by score descending, then ascending physical page for full determinism.
	slices.SortFunc(ranked, func(a, b scored) int {
		if a.score != b.score {
			if a.score > b.score {
				return -1
			}
			return 1
		}
		return cmp.Compare(a.page.PhysicalPage, b.page.PhysicalPage)
	})

	take := min(len(ranked), maxPagesPerPDF)
	chosen := ranked[:take]
	// Final verified pages MUST be sorted strictly ascending.
	slices.SortFunc(chosen, func(a, b scored) int {
		return cmp.Compare(a.page.PhysicalPage, b.page.PhysicalPage)
	})

	verified := make([]int, 0, len(chosen))
	excerpts := make([]PageExcerpt, 0, len(chosen))
	fullChosen := make([]PageExcerpt, 0, len(chosen))
	totalChars := 0
	for _, c := range chosen {
		excerptText := TruncateRunes(c.fullText, MaxExcerptChars)
		verified = append(verified, c.page.PhysicalPage)
		excerpts = append(excerpts, PageExcerpt{
			PhysicalPage: c.page.PhysicalPage,
			Score:        c.score,
			Text:         excerptText,
		})
		fullChosen = append(fullChosen, PageExcerpt{
			PhysicalPage: c.page.PhysicalPage,
			Score:        c.score,
			Text:         c.fullText,
		})
		totalChars += utf8.RuneCountInString(excerptText)
	}
	statements := ExtractKeyStatements(fullChosen, 12)
	return verified, excerpts, statements, totalChars
}
