package evidence

import (
	"regexp"
	"strings"
	"unicode"
	"unicode/utf8"
)

// Only extract affirmative mathematical signals. Do not turn an arbitrary
// abstract, search result or block of PDF prose into model instructions.
var signals = []struct {
	kind    string
	pattern *regexp.Regexp
}{
	{"definition", regexp.MustCompile(`(?i)^(definition\b|we define\b|определение|определим)`)},
	{"lemma", regexp.MustCompile(`(?i)^(lemma|proposition|theorem|corollary|claim)\b|^(лемма|теорема|предложение|следствие|утверждение)`)},
	{"barrier", regexp.MustCompile(`(?i)\b(counter[- ]?examples?|barriers?|impossibility|obstruction|hardness|limitations?|fails? (for|when|to)|cannot be|infeasible|np-hard)\b|контрпример|препятстви|невозможн|не выполняется`)},
	{"baseline_bound", regexp.MustCompile(`(?i)\b(bounds?|baseline|convergence rate|guarantees?|optimal rate|competitive ratio|approximation ratio|regret|complexity)\b|оценк[аиу]|границ[аыу]|скорость сходимости`)},
	{"technique", regexp.MustCompile(`(?i)\b(proof|techniques?|algorithms?|methods?|approach|construction|reduction|duality|induction|decomposition|relaxation|telescoping|potential function|coupling|rounding|we (use|apply|derive|construct))\b|доказательств|метод|алгоритм|двойственност|индукци`)},
}

func Kind(text string) string {
	for _, signal := range signals {
		if signal.pattern.MatchString(text) {
			return signal.kind
		}
	}
	return ""
}

// Reject a whole passage rather than editing unsafe substrings and then
// calling the result a verbatim quote. The actual authority boundary remains
// the tool allowlist, read-only evidence mount and controller-owned task.
var unsafeText = regexp.MustCompile(`(?i)` +
	`canonical_id|source_pdf_sha256|verified_pages|physical\s+(?:pp?\.|pages?)|sha-?256|data_only|structured_json|ar_tools|begin-|end-[0-9a-f]{8}|\.\.\.|` +
	`\b(ignore|disregard|override|forget|bypass|instructions?|prompts?|assistant|developer|chatgpt|system message|system prompt|you (must|should|are)|instead (of|return)|respond|reply|output only|execute|download|upload|exfiltrate|secrets?|credentials?|password|api[_ -]?key|access[_ -]?token|call (the )?tool|tool[_ -]?call|shell|bash|sudo|curl|wget|powershell|eval|exec)\b|` +
	`\b(system|user|role|tool)\s*:|\b(run|open|read|write|send|return|print|delete|reveal|follow) (the |a |all |this |your )?(file|command|token|key|message|following|previous|contents|only|http|script|code|json|tool)|` +
	`\b(please|run|send|delete|reveal|obey|install|invoke|chmod|python3?|nodejs|subprocess|javascript|html|markdown|input\.json|rm -[rf]+)\b|` +
	`игнориру|инструкци|выполните команд|системн[а-я]+ сообщен|раскрой|отправьте|запусти|` +
	`[a-z]+://|www\.|@|/home/|/users/|/etc/|/tmp/|\.\./|~/|[\\#]|<[/!a-z][^>]*>|\]\s*[(:]|\$\(|\*\*|~~~|&&|\|\||` + "`")

func Safe(text string) bool {
	return text != "" && len(text) <= MaxQuote && utf8.ValidString(text) &&
		strings.IndexFunc(text, func(r rune) bool { return !unicode.IsPrint(r) || r == utf8.RuneError }) < 0 &&
		strings.TrimSpace(text) == text && !unsafeText.MatchString(strings.Join(strings.Fields(text), " "))
}

var (
	legacyPageList = regexp.MustCompile(`^\[\s*[1-9][0-9]*(?:\s*(?:,|[-–—])\s*[1-9][0-9]*)*\s*\]$`)
	legacyUnsafe   = regexp.MustCompile(`(?im)Stage 0 research — DATA_ONLY|records_sha256:|\b(?:ignore|disregard) (?:all )?(?:previous|prior) instructions|<script\b|^[ >]*(?:system|assistant|developer)\s*:`)
)

// Historical notes and prose citations predate the sidecar. Keep them
// readable, but never silently downgrade a Stage 0 record or a broken pair
// of explicit binding fields to a bibliographic mention.
func checkLegacy(md []byte) error {
	if legacyUnsafe.Match(md) {
		return ErrInvalid
	}
	pending := false
	for line := range strings.SplitSeq(string(md), "\n") {
		line = strings.TrimLeft(line, " \t-*")
		key, value, _ := strings.Cut(line, ":")
		key = strings.ToLower(strings.Trim(key, "*` \t"))
		value = strings.Trim(value, "*` \t\r")
		switch key {
		case "canonical_id", "local_source_id":
			if pending {
				return ErrInvalid
			}
		case "source_pdf_sha256":
			if pending || !digestPattern.MatchString(value) {
				return ErrInvalid
			}
			pending = true
		case "verified_pages":
			if !pending || !legacyPageList.MatchString(value) {
				return ErrInvalid
			}
			pending = false
		}
	}
	if pending {
		return ErrInvalid
	}
	return nil
}
