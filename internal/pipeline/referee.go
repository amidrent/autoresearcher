package pipeline

import (
	"bytes"
	"errors"
	"fmt"
	"iter"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"

	"autoresearcher/internal/intake/evidence"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
)

const (
	formalistPath   = "07_referee/formalist_audit.json"
	formalistReport = "07_referee/FORMALIST_AUDIT.md"
	refereePath     = "07_referee/siam_referee_audit.json"
	refereeReport   = "07_referee/REFEREE_AUDIT.md"
	defensePath     = "07_referee/DEFENSE_RU.md"
)

type Bindings struct {
	PaperTeXSHA256     string `json:"paper_tex_sha256"`
	PaperPDFSHA256     string `json:"paper_pdf_sha256"`
	ClaimMapSHA256     string `json:"claim_map_sha256"`
	AuditReceiptSHA256 string `json:"audit_receipt_sha256"`
}

type Review struct {
	Bindings
	Model        string `json:"model"`
	SessionID    string `json:"session_id"`
	Verdict      string `json:"verdict"`
	ReportSHA256 string `json:"report_sha256"`
}

type FormalistAudit struct {
	Review
	FormalistFamily string `json:"formalist_family"`
}

type RefereeAudit struct {
	Review
	RefereeFamily string `json:"referee_family"`
}

func (r *run) independentV1(v Review, family string, report []byte) bool {
	return family != "" && !slices.Contains(r.contributingFamilies(), family) && r.evidencePolicy().ModelToFamily(v.Model) == family &&
		strings.TrimSpace(v.SessionID) != "" && v.SessionID == strings.TrimSpace(v.SessionID) &&
		v.Bindings == r.bindings && v.ReportSHA256 == digest(report)
}

func (r *run) referee() error {
	if r.sealed != nil {
		return r.checkHistory()
	}
	if !r.archival {
		return errors.New("missing sealed v2 paper")
	}
	var formal FormalistAudit
	if err := decode(r.root, formalistPath, &formal); err != nil {
		return err
	}
	text, err := document(r.root, formalistReport, maxDocument)
	if err != nil || formal.Verdict != "APPROVE" || !singleVerdict(text, formal.Verdict) || !r.independentV1(formal.Review, formal.FormalistFamily, text) {
		return errors.New("invalid formalist approval")
	}
	if err := r.siam(formal.SessionID, formal.FormalistFamily); err != nil {
		return err
	}
	defense, err := document(r.root, defensePath, maxDocument)
	if err != nil || len(bytes.TrimSpace(defense)) < 200 {
		return errors.New("missing or short defense")
	}
	return nil
}

func (r *run) siam(formalSession, formalFamily string) error {
	var siam RefereeAudit
	if err := decode(r.root, refereePath, &siam); err != nil {
		return err
	}
	text, err := document(r.root, refereeReport, maxDocument)
	if err != nil || siam.SessionID == formalSession || siam.RefereeFamily == formalFamily || !r.independentV1(siam.Review, siam.RefereeFamily, text) {
		return errors.New("invalid independent SIAM review")
	}
	if !siam.approves(text) {
		return errors.New("missing SIAM approval verdict")
	}
	return nil
}

// Count verdict lines before interpreting their values: an unknown or empty
// decision must not disappear next to an otherwise valid approval.
var verdictLine = regexp.MustCompile(`(?im)^[ \t]*(?:(?:final|editorial)[ \t]+)?verdict[ \t]*:(.*)$`)

func singleVerdict(text []byte, want string) bool {
	matches := verdictLine.FindAllSubmatch(text, 2)
	if len(matches) != 1 {
		return false
	}
	value := strings.TrimSpace(string(matches[0][1]))
	value = strings.TrimSpace(strings.TrimSuffix(value, "."))
	return value == want || value == "**"+want+"**"
}

func (a RefereeAudit) approves(text []byte) bool {
	return (a.Verdict == "READY_FOR_ARXIV" || a.Verdict == "APPROVED_FOR_ARCHIVE") && singleVerdict(text, a.Verdict)
}

var contours = [...]struct{ role, review, report, structured, schema string }{
	1: {"formalist", "c1_review.json", "FORMALIST_AUDIT.md", "statement_audit.json", paper.StatementAuditSchema},
	2: {"a_star", "c2_review.json", "REFEREE_AUDIT.md", "a_star_audit.json", paper.AStarAuditSchema},
	3: {"editor", "c3_review.json", "EDITOR_AUDIT.md", "editor_audit.json", paper.EditorAuditSchema},
}

type finding struct{ hash, severity, category string }

type pcReview struct {
	env         paper.PCReviewEnvelope
	hash        string
	findings    map[string]finding
	resolutions []paper.PriorFindingResolution
	astar       paper.AStarAudit
	editor      paper.EditorAudit
}

func (r *run) independent(env paper.PCReviewEnvelope, family string, excludeFamilies []string, seenSessions map[string]bool, report, structured []byte) bool {
	if r.reviewBindingError(env, family, excludeFamilies, seenSessions, report, structured) != nil ||
		!novelty.VerifyV3(r.evidencePolicy(), novelty.V3PCReview, env, env.Signature) {
		return false
	}
	seenSessions[env.SessionID] = true
	return true
}

func (r *run) reviewBindingError(env paper.PCReviewEnvelope, family string, excludeFamilies []string, seenSessions map[string]bool, report, structured []byte) error {
	if family == "" || env.Family != family || slices.Contains(excludeFamilies, family) || r.evidencePolicy().ModelToFamily(env.Model) != family {
		return errors.New("PC family independence violation")
	}
	id := strings.TrimSpace(env.SessionID)
	if id == "" || id != env.SessionID || seenSessions == nil || seenSessions[id] || strings.IndexFunc(id, func(c rune) bool { return !unicode.IsGraphic(c) }) >= 0 {
		return errors.New("invalid or duplicate PC session_id")
	}
	if env.Bindings.SourceExtractsSHA256 != r.bindingsV2.SourceExtractsSHA256 {
		return errors.New("RC-01: stale source_extracts_sha256 review binding")
	}
	if env.Bindings != r.bindingsV2 {
		return errors.New("PC review binding mismatch")
	}
	if env.ReportSHA256 != digest(report) {
		return errors.New("PC report_sha256 mismatch")
	}
	if env.StructuredOutputSHA256 != digest(structured) {
		return errors.New("PC structured_output_sha256 mismatch")
	}
	return nil
}

func (r *run) readReview(s *sealedPaper, c int, formalist string, sessions map[string]bool) (*pcReview, error) {
	spec := contours[c]
	dir := roundDir(s.receipt.Round)
	env, hash, err := readJSON[paper.PCReviewEnvelope](r.root, dir+spec.review)
	if err != nil {
		return nil, err
	}
	if env.SchemaVersion != paper.PCReviewSchema || env.Role != spec.role || env.Round != s.receipt.Round || env.StructuredOutputSchema != spec.schema {
		return nil, errors.New("PC review schema, role or round mismatch")
	}
	report, err := document(r.root, dir+spec.report, maxDocument)
	if err != nil {
		return nil, err
	}
	structured, err := document(r.root, dir+spec.structured, maxDocument)
	if err != nil {
		return nil, err
	}
	excluded := r.contributingFamilies()
	if c == 2 {
		excluded = append(excluded, formalist)
	}
	if !r.independent(env, env.Family, excluded, sessions, report, structured) {
		if err := r.reviewBindingError(env, env.Family, excluded, sessions, report, structured); err != nil {
			return nil, fmt.Errorf("%s: %w", spec.role, err)
		}
		return nil, fmt.Errorf("%s: invalid PC Ed25519 signature", spec.role)
	}
	if !utf8.Valid(report) || verdictLine.Match(report) && !singleVerdict(report, env.Verdict) {
		return nil, errors.New("invalid or contradictory PC report")
	}
	v := &pcReview{env: env, hash: hash, findings: map[string]finding{}}
	switch c {
	case 1:
		err = v.checkStatements(r, s, structured)
	case 2:
		err = v.checkAStar(s, structured)
	case 3:
		err = v.checkEditor(s, structured)
	}
	if err != nil {
		return nil, fmt.Errorf("%s: %w", spec.structured, err)
	}
	return v, nil
}

func (v *pcReview) record(id, severity, category string, entry any) error {
	if _, seen := v.findings[id]; seen || id == "" {
		return errors.New("duplicate or empty finding_id")
	}
	b, err := novelty.Canonical(entry)
	if err != nil {
		return err
	}
	v.findings[id] = finding{digest(b), severity, category}
	return nil
}

// TeX is deliberately a bounded language here. Only literal environment
// declarations and literal begin/end pairs are classifiable. A declaration
// inside a group (including a macro replacement) is never treated as a
// top-level declaration merely because its text looks familiar.
var (
	texToken       = regexp.MustCompile(`\\(?:@@input|[a-zA-Z]+|.)|[{}\]]`)
	macroTarget    = regexp.MustCompile(`^\\([a-zA-Z]+|.)`)
	literalEnv     = regexp.MustCompile(`^[a-zA-Z][a-zA-Z0-9_.:@-]*\*?$`)
	formalBuiltin  = regexp.MustCompile(`^(?:theorem|lemma|proposition|corollary|definition|conjecture|claim|fact|assumption|thm|lem|prop|cor|defn|def|conj)\*?$`)
	informalName   = regexp.MustCompile(`^(?:remark|example|notation|observation|proof|note|warning)$`)
	unsupportedEnv = errors.New("C0_LATEX_UNSUPPORTED_ENV: unsupported TeX command or environment")
)

func informal(s string) bool {
	if strings.ContainsAny(s, `\{}`) {
		return false
	} // never exempt a computed title
	s = strings.TrimFunc(strings.ToLower(s), func(r rune) bool { return unicode.IsSpace(r) || unicode.IsPunct(r) || unicode.IsNumber(r) })
	return informalName.MatchString(s)
}

func spaceTrim(s string) string { return strings.TrimLeft(s, " \t\n\r") }

// Consume one balanced argument. Wrapping braces inside a [...] option are
// significant (e.g. name={Main lemma}); escaped delimiters are data.
func texArg(src string, open byte) (string, string, bool) {
	s := spaceTrim(src)
	if len(s) == 0 || s[0] != open {
		return "", src, false
	}
	braces := 0
	for i := 1; i < len(s); i++ {
		switch s[i] {
		case '\\':
			i++
		case '{':
			braces++
		case '}':
			if braces == 0 {
				if open != '{' {
					return "", src, false
				}
				return strings.TrimSpace(s[1:i]), s[i+1:], true
			}
			braces--
		case ']', ')':
			if (open == '[' && s[i] == ']' || open == '(' && s[i] == ')') && braces == 0 {
				return strings.TrimSpace(s[1:i]), s[i+1:], true
			}
		}
	}
	return "", src, false
}

// Split the option list only at top-level commas. In particular, the title
// {Remark, Lemma} must never acquire the exemption for a literal Remark.
func declarationTitle(options string) (string, error) {
	var title string
	for options != "" {
		key, rest, hasValue := strings.Cut(options, "=")
		if before, after, bare := strings.Cut(key, ","); bare {
			if strings.TrimSpace(before) == "name" || strings.TrimSpace(before) == "title" {
				return "", unsupportedEnv
			}
			options = after + "=" + rest
			continue
		}
		if !hasValue {
			break
		}
		var value string
		if strings.HasPrefix(spaceTrim(rest), "{") {
			var ok bool
			value, rest, ok = texArg(rest, '{')
			rest = spaceTrim(rest)
			if !ok || rest != "" && rest[0] != ',' {
				return "", unsupportedEnv
			}
			options = strings.TrimPrefix(rest, ",")
		} else {
			value, options, _ = strings.Cut(rest, ",")
		}
		switch strings.TrimSpace(key) {
		case "name", "title":
			if title != "" || strings.TrimSpace(value) == "" {
				return "", unsupportedEnv
			}
			title = strings.TrimSpace(value)
		}
	}
	return title, nil
}

func theoremDeclaration(cmd, rest string) (string, bool, error) {
	rest = strings.TrimPrefix(spaceTrim(rest), "*")
	title := ""
	if cmd == `\declaretheorem` {
		opts, tail, ok := texArg(rest, '[')
		if ok {
			rest = tail
			var err error
			title, err = declarationTitle(opts)
			if err != nil {
				return "", false, err
			}
		}
	}
	name, rest, ok := texArg(rest, '{')
	if !ok || !literalEnv.MatchString(name) {
		return "", false, unsupportedEnv
	}
	if cmd == `\newtheorem` {
		if _, tail, ok := texArg(rest, '['); ok {
			rest = tail
		}
		title, _, ok = texArg(rest, '{')
		if !ok || title == "" {
			return "", false, unsupportedEnv
		}
	} else if title == "" {
		title = name
	}
	// Builtins cannot be demoted by renaming them. Both halves of a custom
	// declaration must independently qualify for the informal exemption.
	return name, !informal(name) || !informal(title), nil
}

// Consume control symbols (including escaped backslashes) as single tokens.
// Stream locations instead of retaining an index for every brace in a paper.
func texTokens(tex string) iter.Seq2[string, string] {
	return func(yield func(string, string) bool) {
		for rest := tex; ; {
			loc := texToken.FindStringIndex(rest)
			if loc == nil || !yield(rest[loc[0]:loc[1]], rest[loc[1]:]) {
				return
			}
			rest = rest[loc[1]:]
		}
	}
}

func forbiddenTeX(cmd string) bool {
	switch cmd {
	case `\input`, `\include`, `\InputIfFileExists`, `\IfFileExists`, `\@@input`, `\filecontents`,
		`\import`, `\subimport`, `\subfile`, `\includefrom`, `\verbatiminput`, `\lstinputlisting`,
		`\VerbatimInput`, `\subincludefrom`, `\inputminted`, `\CatchFileDef`, `\CatchFileEdef`,
		`\openin`, `\openout`, `\newwrite`, `\immediate`, `\write`,
		`\UseName`, `\ExpandArgs`, `\expandafter`, `\NewEnvironmentCopy`, `\RenewEnvironmentCopy`, `\DeclareEnvironmentCopy`,
		`\NewCommandCopy`, `\RenewCommandCopy`, `\DeclareCommandCopy`,
		`\csuse`, `\csdef`, `\csedef`, `\csgdef`, `\csxdef`, `\cslet`, `\letcs`, `\csletcs`,
		`\newrobustcmd`, `\renewrobustcmd`, `\providerobustcmd`, `\AtBeginEnvironment`, `\BeforeBeginEnvironment`, `\LetLtxMacro`,
		`\csname`, `\catcode`, `\scantokens`, `\everyeof`, `\makeatletter`, `\let`, `\futurelet`,
		`\ExplSyntaxOn`, `\directlua`, `\latelua`, `\lccode`, `\uccode`, `\lowercase`, `\uppercase`,
		`\active`, `\mathcode`, `\chardef`,
		`\table`, `\tabular`, `\longtable`, `\tabularx`, `\halign`,
		`\newenvironment`, `\renewenvironment`, `\provideenvironment`, `\NewDocumentEnvironment`,
		`\RenewDocumentEnvironment`, `\DeclareDocumentEnvironment`, `\ProvideDocumentEnvironment`,
		`\newshadedtheorem`, `\newframedtheorem`, `\newtcolorbox`, `\NewTColorBox`, `\DeclareTColorBox`, `\newmdenv`,
		`\spnewtheorem`, `\newmdtheoremenv`, `\newtcbtheorem`, `\NewTcbTheorem`, `\declaretheoremstyle`:
		return true
	}
	return false
}

// Count only groups at the definition's base: a braced target, an xparse
// argument specification and the replacement body. Braces inside a default
// argument do not finish a group; the first ungrouped ']' ends the option.
type macroScope struct {
	base, groups, options int
	inOption              bool
}

func (m *macroScope) next(rest string) bool {
	rest = spaceTrim(rest)
	m.inOption = m.options > 0 && strings.HasPrefix(rest, "[")
	if m.inOption {
		m.options--
		return true
	}
	return strings.HasPrefix(rest, "{")
}

func macroHeader(cmd, rest string, depth int) (macroScope, string, error) {
	m := macroScope{base: depth, groups: 1}
	primitive := false
	rest = spaceTrim(rest)
	switch cmd {
	case `\def`, `\edef`, `\gdef`, `\xdef`:
		// TeX parameter text extends to the first opening brace. In
		// particular '[' is a delimiter here, never an option opener.
		primitive = true
	case `\newcommand`, `\renewcommand`, `\providecommand`, `\DeclareRobustCommand`:
		m.options = 2
		rest = spaceTrim(strings.TrimPrefix(rest, "*"))
	default: // (Expandable)DocumentCommand
		m.groups++
	}
	braced := !primitive && strings.HasPrefix(rest, "{")
	if braced {
		rest = spaceTrim(rest[1:])
		m.groups++
	}
	target := macroTarget.FindStringSubmatch(rest)
	if target == nil {
		return m, "", unsupportedEnv
	}
	rest = spaceTrim(rest[len(target[0]):])
	if braced {
		if !strings.HasPrefix(rest, "}") {
			return m, "", unsupportedEnv
		}
	} else if !primitive && !m.next(rest) {
		return m, "", unsupportedEnv
	}
	name := strings.ToLower(target[1])
	if name == "begin" || name == "label" || strings.HasPrefix(name, "end") || formalBuiltin.MatchString(name) || informalName.MatchString(name) {
		return m, "", unsupportedEnv
	}
	return m, target[1], nil
}

// Both the Stage 6 mechanical index and the Stage 7 formal census must see
// the same literal language. Neither stage expands macros or loads TeX files.
func screenTeX(tex string) (map[string]bool, error) {
	if strings.Contains(tex, "^^") {
		return nil, unsupportedEnv
	}
	declared, targets, macroUses := map[string]bool{}, map[string]bool{}, map[string]bool{}
	var definitions []macroScope
	depth, body := 0, false
	for cmd, rest := range texTokens(tex) {
		if forbiddenTeX(cmd) {
			return nil, unsupportedEnv
		}
		var scope *macroScope
		if len(definitions) != 0 {
			scope = &definitions[len(definitions)-1]
		}
		switch cmd {
		case "{":
			depth++
		case "}":
			depth--
			if depth < 0 || scope != nil && depth < scope.base {
				return nil, unsupportedEnv
			}
			if scope != nil && depth == scope.base && !scope.inOption {
				scope.groups--
				if scope.groups == 0 {
					definitions = definitions[:len(definitions)-1]
				} else if !scope.next(rest) {
					return nil, unsupportedEnv
				}
			}
		case "]":
			if scope != nil && depth == scope.base && scope.inOption && !scope.next(rest) {
				return nil, unsupportedEnv
			}
		case `\def`, `\edef`, `\gdef`, `\xdef`, `\newcommand`, `\renewcommand`, `\providecommand`, `\DeclareRobustCommand`,
			`\NewDocumentCommand`, `\RenewDocumentCommand`, `\ProvideDocumentCommand`, `\DeclareDocumentCommand`,
			`\NewExpandableDocumentCommand`, `\RenewExpandableDocumentCommand`, `\ProvideExpandableDocumentCommand`, `\DeclareExpandableDocumentCommand`:
			if scope != nil && depth == scope.base {
				return nil, unsupportedEnv
			}
			m, name, err := macroHeader(cmd, rest, depth)
			if err != nil {
				return nil, err
			}
			targets[name] = true
			definitions = append(definitions, m)
		case `\newtheorem`, `\declaretheorem`:
			if depth != 0 || body || scope != nil {
				return nil, unsupportedEnv
			}
			name, formal, err := theoremDeclaration(cmd, rest)
			if err != nil {
				return nil, err
			}
			if _, dup := declared[name]; dup {
				return nil, unsupportedEnv
			}
			declared[name] = formal
		case `\begin`, `\end`:
			name, _, ok := texArg(rest, '{')
			if scope != nil || !ok || !literalEnv.MatchString(name) || strings.TrimSuffix(name, "*") == "filecontents" {
				return nil, unsupportedEnv
			}
			if cmd == `\begin` && name == "document" && depth == 0 {
				body = true
			}
		case `\label`:
			label, _, ok := texArg(rest, '{')
			if scope != nil || !ok || strings.ContainsAny(label, "#{}") {
				return nil, unsupportedEnv
			}
		default:
			// Calling a theorem macro directly bypasses the begin/end census.
			name := strings.TrimPrefix(cmd, `\`)
			if formalBuiltin.MatchString(name) || declared[name] {
				return nil, unsupportedEnv
			}
			if scope != nil {
				if cmd == `\includegraphics` || strings.HasPrefix(strings.ToLower(name), "cite") || cmd != `\\` && citeCmd.MatchString(cmd) {
					return nil, unsupportedEnv
				}
				macroUses[name] = true // A formal declaration may follow this definition.
			}
		}
	}
	if depth != 0 || len(definitions) != 0 {
		return nil, unsupportedEnv
	}
	for name, formal := range declared {
		base := strings.TrimSuffix(name, "*")
		if targets[base] || formal && macroUses[base] {
			return nil, unsupportedEnv
		}
	}
	return declared, nil
}

func formalLabels(tex string) (map[string]bool, error) {
	tex = uncomment(tex)
	declared, err := screenTeX(tex)
	if err != nil {
		return nil, err
	}
	labels := map[string]bool{}
	type env struct {
		name, label string
		formal      bool
	}
	var stack []env
	for cmd, rest := range texTokens(tex) {
		switch cmd {
		case `\begin`, `\end`:
			name, _, _ := texArg(rest, '{') // already checked by screenTeX
			if cmd == `\begin` {
				formal, exact := declared[name]
				if !exact {
					formal = declared[strings.TrimSuffix(name, "*")]
				}
				formal = formal || formalBuiltin.MatchString(strings.ToLower(name))
				stack = append(stack, env{name: name, formal: formal})
				continue
			}
			if len(stack) == 0 || stack[len(stack)-1].name != name {
				return nil, errors.New("unbalanced formal environment")
			}
			current := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if current.formal {
				if current.label == "" {
					return nil, fmt.Errorf("unlabeled formal environment %s", name)
				}
				labels[current.label] = true
			}
		case `\label`:
			if len(stack) == 0 || !stack[len(stack)-1].formal {
				continue
			}
			label, _, ok := texArg(rest, '{')
			current := &stack[len(stack)-1]
			if !ok || label == "" || current.label != "" || labels[label] || strings.ContainsAny(label, "{}\\ \t\n") {
				return nil, errors.New("invalid or duplicate formal environment label")
			}
			current.label = label
		}
	}
	if len(stack) != 0 {
		return nil, errors.New("unterminated formal environment")
	}
	return labels, nil
}

func (r *run) matchesSpan(e paper.StatementAuditEntry, claimed string) bool {
	d, ok := r.spans[e.LeanDecl]
	return ok && (claimed == "" || claimed == d.Name) && e.LeanFile == d.File && e.LeanLineStart == d.LineStart && e.LeanLineEnd == d.LineEnd
}

func (v *pcReview) checkStatements(r *run, s *sealedPaper, raw []byte) error {
	var a paper.StatementAudit
	if novelty.Decode(raw, &a) != nil || a.SchemaVersion != paper.StatementAuditSchema || a.Verdict != v.env.Verdict || !slices.Contains([]string{"APPROVE", "REQUEST_CHANGES", "REVISE"}, a.Verdict) {
		return errors.New("invalid statement audit schema or verdict")
	}
	v.resolutions = a.PriorFindingResolutions
	labels, err := formalLabels(string(s.tex))
	if err != nil {
		return err
	}
	for _, e := range a.Entries {
		if !labels[e.TeXLabel] || e.FindingID != "C1-STMT-"+e.TeXLabel {
			return errors.New("duplicate or unmatched formal environment entry")
		}
		delete(labels, e.TeXLabel)
		if !r.matchesSpan(e, s.claimDecls[e.TeXLabel]) {
			return fmt.Errorf("%s: unknown Lean declaration or proof_profile span", e.FindingID)
		}
		if err := v.record(e.FindingID, e.Severity, "statement", e); err != nil {
			return err
		}
		// A historical request for revision may report the very defect it
		// asks the next draft to fix. It can never count as an effective pass.
		if a.Verdict != "APPROVE" && (e.Severity == "FATAL" || e.Severity == "MAJOR") && e.Verdict != "PASS" && e.Verdict != "" {
			continue
		}
		if !e.HypothesesMatch || !e.QuantifiersMatch || !e.ConstantsMatch {
			return errors.New("hypotheses, quantifiers or constants mismatch")
		}
		if e.VacuousnessCheck != "non_vacuous" {
			return errors.New("failed vacuousness_check")
		}
		if strings.TrimSpace(e.VacuousnessWitness) == "" {
			return errors.New("empty vacuousness_witness")
		}
		if e.Verdict != "PASS" || !slices.Contains([]string{"", "NONE", "INFO", "MINOR"}, e.Severity) {
			return errors.New("unresolved statement finding or non-PASS verdict")
		}
	}
	if len(labels) != 0 {
		return errors.New("omitted mandatory formal environment")
	}
	return v.checkCitations(s, a)
}

var (
	citeCmd        = regexp.MustCompile(`(?i)\\(?:\\|(?:auto|paren|text|foot|footfull|super|smart|full)?cites?\b|cite(?:t|p|alt|alp|author|fullauthor|title|year|yearpar|date|url|num|a|n|field|name|list)\b)`)
	inlineBib      = regexp.MustCompile(`\\(?:begin\s*\{\s*thebibliography\s*\}|thebibliography\b|bibitem\b)`)
	sourceIdentity = regexp.MustCompile(`(?i)\b(canonical_id|doi|arxiv|math-?net(?:\.ru)?)\b[ \t]*[:=]?[ \t]*([^\s,;]+)`)
	sourceField    = regexp.MustCompile(`(?i)^(?:source_pdf_sha256|sha-?256|verified_pages|physical\s+pp?\.?|physical\s+pages?|excerpt|quote)\b`)
	sourceLabel    = regexp.MustCompile(`(?i)^(?:source|paper|reference|bib_key)\b(?:[ \t]+[\w.-]+)?[ \t]*[:=]`)
	sourceDigest   = regexp.MustCompile(`(?i)\b(?:source_pdf_sha256|sha-?256)\s*[:=]?\s*([a-f0-9]{64})\b`)
	sourcePageList = regexp.MustCompile(`(?i)\b(?:verified_pages|physical\s+(?:pp?\.|pages?))\s*[:=]?\s*(\[[^\]\n]*\]|[0-9]+(?:\s*[-–—]\s*[0-9]+)?(?:\s*,\s*[0-9]+(?:\s*[-–—]\s*[0-9]+)?)*)`)
)

func citationKeys(rest string, multi bool) ([]string, error) {
	rest = spaceTrim(strings.TrimPrefix(spaceTrim(rest), "*"))
	var keys []string
	for {
		for len(rest) > 0 && (rest[0] == '[' || multi && rest[0] == '(') {
			_, tail, ok := texArg(rest, rest[0])
			if !ok {
				return nil, errors.New("RC-01: malformed citation option")
			}
			rest = spaceTrim(tail)
		}
		list, tail, ok := texArg(rest, '{')
		if !ok {
			return nil, errors.New("RC-01: malformed citation")
		}
		keys = append(keys, strings.Split(list, ",")...)
		rest = spaceTrim(tail)
		if !multi || len(rest) == 0 || rest[0] != '{' && rest[0] != '[' {
			return keys, nil
		}
	}
}

// Recount the TeX, too: omitting the same occurrence from both signed JSON
// files must not turn a missing attribution into 100% coverage.
func occurrences(s *sealedPaper) (map[string]paper.CitationOccurrence, error) {
	tex := uncomment(string(s.tex))
	if inlineBib.MatchString(tex) {
		return nil, errors.New("C0_BIB_INLINE")
	}
	out := map[string]paper.CitationOccurrence{}
	line, prev, seq := 1, 0, 0
	for _, loc := range citeCmd.FindAllStringIndex(tex, -1) {
		if tex[loc[0]:loc[1]] == `\\` {
			continue
		}
		if delta := strings.Count(tex[prev:loc[0]], "\n"); delta != 0 {
			line += delta
			seq = 0
		}
		prev = loc[0]
		cmd := strings.ToLower(tex[loc[0]:loc[1]])
		keys, err := citationKeys(tex[loc[1]:], strings.HasSuffix(cmd, "cites"))
		if err != nil {
			return nil, err
		}
		for _, key := range keys {
			if len(out) >= len(s.bib.Occurrences) {
				return nil, errors.New("RC-01: incomplete citation occurrence inventory")
			}
			key = strings.TrimSpace(key)
			seq++
			id := fmt.Sprintf("CITE-%s-L%d-%d", key, line, seq)
			if _, ok := s.bib.Entries[key]; !ok {
				return nil, errors.New("RC-01: missing cited bib_key")
			}
			out[id] = paper.CitationOccurrence{OccurrenceID: id, BibKey: key, TeXLine: line}
		}
	}
	if len(out) != len(s.bib.Occurrences) {
		return nil, errors.New("RC-01: incomplete citation occurrence inventory")
	}
	seen := map[string]bool{}
	for _, o := range s.bib.Occurrences {
		want, ok := out[o.OccurrenceID]
		if !ok || seen[o.OccurrenceID] || want.BibKey != o.BibKey || want.TeXLine != o.TeXLine {
			return nil, errors.New("RC-01: duplicate or unbound citation occurrence")
		}
		seen[o.OccurrenceID] = true
	}
	return out, nil
}

func inExcerpt(quote, text string) bool {
	return strings.Contains(strings.Join(strings.Fields(text), " "), strings.Join(strings.Fields(quote), " "))
}

func (v *pcReview) checkCitations(s *sealedPaper, a paper.StatementAudit) error {
	pending, err := occurrences(s)
	if err != nil {
		return err
	}
	if pin := s.bindings.CitationsTraceSHA256; pin != "" && digest(s.trace) != pin {
		return errors.New("missing or changed winning citation trace")
	}
	mentionOnly, err := paper.CheckWinningCitations(s.trace, s.refs, s.tex, s.bib)
	if err != nil {
		return err
	}
	sources := frozenSources(s.extracts)
	for _, c := range a.CitationSemantics {
		o, ok := pending[c.OccurrenceID]
		if !ok || o.BibKey != c.BibKey || o.TeXLine != c.TeXLine || c.FindingID != "C1-CITE-"+c.OccurrenceID {
			return errors.New("RC-01: duplicate or unmatched citation_semantics")
		}
		delete(pending, c.OccurrenceID)
		if strings.TrimSpace(c.ClaimedFact) == "" || strings.TrimSpace(c.EvidenceQuote) == "" {
			return errors.New("RC-01: empty claimed_fact or evidence_quote")
		}
		entry := s.bib.Entries[c.BibKey]
		switch c.CitationRole {
		case "mathematical_claim":
			b := entry.ExtractSourceBinding
			if mentionOnly[c.BibKey] || b.CanonicalID != entry.CanonicalID || !sources[b.CanonicalID].supports(b, c) {
				return errors.New("RC-01: bib_key-bound source, physical page or quote mismatch")
			}
		case "bibliographic_mention":
			if !inExcerpt(c.EvidenceQuote, strings.Join([]string{entry.Title, strings.Join(entry.Authors, " "), strconv.Itoa(entry.Year), entry.Abstract, entry.CanonicalID}, " ")) {
				return errors.New("RC-01: missing bibliographic evidence_quote")
			}
		default:
			return errors.New("RC-01: unclassified citation_role")
		}
		severity := ""
		if c.SemanticStatus != "verified" {
			if a.Verdict == "APPROVE" || (c.SemanticStatus != "unsupported" && c.SemanticStatus != "misattributed") {
				return errors.New("RC-01: citation semantic_status is not verified")
			}
			severity = "FATAL"
		}
		if err := v.record(c.FindingID, severity, "citation", c); err != nil {
			return err
		}
	}
	if len(pending) != 0 {
		return errors.New("RC-01: omitted citation_semantics occurrence")
	}
	return nil
}

// Frozen sources use either explicit canonical_id/source_pdf_sha256/
// verified_pages fields or a prose bullet (DOI ..., physical pp. ..., SHA-256
// ...). Hash, page and quotation must all come from that SAME source block.
type frozenSource struct {
	hash, text string
	pages      []int
	pageBound  bool
}

func (s frozenSource) supports(b paper.ExtractSourceBinding, c paper.CitationOccurrenceAudit) bool {
	if !shaPattern.MatchString(s.hash) || b.SourcePDFSHA256 != s.hash || c.SourcePDFSHA256 != s.hash ||
		!slices.Equal(b.VerifiedPages, s.pages) || !slices.Contains(s.pages, c.PhysicalPage) {
		return false
	}
	if !s.pageBound {
		return inExcerpt(c.EvidenceQuote, s.text)
	}
	// In Stage 0 records, neither another page of the same paper nor its
	// title, authors or binding fields are evidence for a mathematical claim.
	prefix := fmt.Sprintf("> [p. %d] ", c.PhysicalPage)
	for line := range strings.SplitSeq(s.text, "\n") {
		if strings.HasPrefix(line, prefix) {
			_, quote, ok := strings.Cut(line, ": ")
			if ok && strings.TrimSpace(c.EvidenceQuote) != "" && strings.Contains(quote, c.EvidenceQuote) {
				return true
			}
		}
	}
	return false
}

func extractID(hint, raw string) string {
	id := strings.ToLower(strings.TrimRight(raw, ".]"))
	if strings.Count(id, ")") > strings.Count(id, "(") {
		id = strings.TrimSuffix(id, ")")
	}
	id = strings.TrimPrefix(strings.TrimPrefix(id, "https://"), "http://")
	id = strings.TrimPrefix(strings.TrimPrefix(id, "doi.org/"), "dx.doi.org/")
	id = strings.TrimPrefix(id, "www.")
	if strings.HasPrefix(id, "10.") {
		return "doi:" + id
	}
	for _, prefix := range []string{"arxiv.org/abs/", "arxiv.org/pdf/", "export.arxiv.org/abs/", "export.arxiv.org/pdf/"} {
		if tail, ok := strings.CutPrefix(id, prefix); ok {
			return "arxiv:" + strings.TrimSuffix(tail, ".pdf")
		}
	}
	if tail, ok := strings.CutPrefix(id, "mathnet.ru/"); ok {
		return "mathnet:" + strings.TrimPrefix(strings.TrimPrefix(tail, "eng/"), "rus/")
	}
	if strings.HasPrefix(id, "math-net:") {
		return "mathnet:" + strings.TrimPrefix(id, "math-net:")
	}
	if strings.Contains(id, ":") {
		return id
	}
	switch strings.ToLower(hint) {
	case "arxiv":
		return "arxiv:" + id
	case "mathnet", "math-net", "math-net.ru", "mathnet.ru":
		return "mathnet:" + id
	}
	return ""
}

func extractPages(list string) []int {
	list = strings.TrimSuffix(strings.TrimPrefix(list, "["), "]")
	var result []int
	for part := range strings.SplitSeq(strings.NewReplacer("–", "-", "—", "-").Replace(list), ",") {
		lo, hi, span := strings.Cut(part, "-")
		if !span {
			hi = lo
		}
		first, e1 := strconv.Atoi(strings.TrimSpace(lo))
		last, e2 := strconv.Atoi(strings.TrimSpace(hi))
		if e1 != nil || e2 != nil || first < 1 || last < first || last > 1000000 || last-first+len(result) >= 10000 {
			return nil
		}
		for p := first; p <= last; p++ {
			result = append(result, p)
		}
	}
	slices.Sort(result)
	return slices.Compact(result)
}

// An ID in a quotation is not an identity field. Besides headings and
// explicit metadata, support the intake's one-line source inventory bullets.
func sourceHeader(body string, bullet bool) (string, bool) {
	if sourceField.MatchString(body) {
		return "", false
	}
	header := strings.HasPrefix(body, "#") || bullet && sourceDigest.MatchString(body)
	m := sourceIdentity.FindStringSubmatch(body)
	if m == nil || !header && !strings.HasPrefix(body, m[0]) && !sourceLabel.MatchString(body) {
		return "", header
	}
	id := extractID(m[1], m[2])
	return id, header || id != "" || strings.EqualFold(m[1], "canonical_id")
}

func frozenSources(raw []byte) map[string]frozenSource {
	out := map[string]frozenSource{}
	var id string
	var block strings.Builder
	flush := func() {
		text := block.String()
		block.Reset()
		hashes, pages := sourceDigest.FindAllStringSubmatch(text, 2), sourcePageList.FindAllStringSubmatch(text, 2)
		if id == "" || len(hashes) == 0 || len(pages) == 0 {
			return
		}
		if _, duplicate := out[id]; duplicate || len(hashes) != 1 || len(pages) != 1 {
			out[id] = frozenSource{}
			return
		}
		out[id] = frozenSource{strings.ToLower(hashes[0][1]), text, extractPages(pages[0][1]), bytes.HasPrefix(raw, []byte(evidence.Header))}
	}
	clean := strings.NewReplacer("`", "", "**", "").Replace(string(raw))
	for line := range strings.SplitSeq(clean, "\n") {
		line = strings.TrimSpace(line)
		body := strings.TrimSpace(strings.TrimPrefix(strings.TrimPrefix(line, "- "), "* "))
		if next, header := sourceHeader(body, body != line); header {
			flush()
			id = next
		}
		block.WriteString(body)
		block.WriteByte('\n')
	}
	flush()
	return out
}

var pcFindingID = regexp.MustCompile(`^C[23]-[0-9]+$`)

func (v *pcReview) addFinding(c int, id, severity, category, detail string, entry any) error {
	if !pcFindingID.MatchString(id) || int(id[1]-'0') != c || !slices.Contains([]string{"MINOR", "MAJOR", "FATAL"}, severity) || strings.TrimSpace(detail) == "" {
		return errors.New("invalid PC finding_id, severity or detail")
	}
	return v.record(id, severity, category, entry)
}

func (v *pcReview) has(severity, category string) bool {
	for _, f := range v.findings {
		if f.severity == severity && (category == "" || f.category == category) {
			return true
		}
	}
	return false
}

func (v *pcReview) visual(pages []paper.PageRender, checks []paper.PageVisualCheck, category string) error {
	if len(checks) != len(pages) {
		return errors.New("incomplete page_visual_checks")
	}
	seen := map[int]bool{}
	for _, check := range checks {
		p := check.Page
		if p < 1 || p > len(pages) || seen[p] || check.PageSHA256 != pages[p-1].SHA256 || strings.TrimSpace(check.Detail) == "" {
			return errors.New("duplicate or unbound page_visual_checks")
		}
		seen[p] = true
		switch check.Verdict {
		case "PASS":
		case "FATAL", "MAJOR", "MINOR":
			if !v.has(check.Verdict, category) {
				return errors.New("unreconciled page_visual_checks finding")
			}
		default:
			return errors.New("unknown page_visual_checks verdict")
		}
	}
	return nil
}

func (v *pcReview) checkAStar(s *sealedPaper, raw []byte) error {
	a := &v.astar
	if novelty.Decode(raw, a) != nil || a.SchemaVersion != paper.AStarAuditSchema || a.Verdict != v.env.Verdict {
		return errors.New("A* schema or verdict mismatch")
	}
	v.resolutions = a.PriorFindingResolutions
	for _, f := range a.Findings {
		if !slices.Contains([]string{"math", "novelty", "significance", "visual", "scope", "defense"}, f.Category) {
			return errors.New("unknown A* category")
		}
		if err := v.addFinding(2, f.FindingID, f.Severity, f.Category, f.Detail, f); err != nil {
			return err
		}
	}
	if err := v.visual(s.lint.Pages, a.PageVisualChecks, "visual"); err != nil {
		return err
	}
	switch a.Verdict {
	case paper.ArchiveOnly:
		if !a.SignificanceBelowVenueBar || v.has("FATAL", "") {
			return errors.New("AD-01: ARCHIVE_ONLY requires below-bar significance and zero unresolved FATAL")
		}
	case paper.ReadyForArXiv:
		if v.has("FATAL", "visual") {
			return errors.New("page_visual_checks: unresolved visual FATAL")
		}
		if v.has("FATAL", "") || v.has("MAJOR", "") {
			return errors.New("unresolved A* FATAL or MAJOR")
		}
	case "REVISE":
		if v.has("FATAL", "") {
			return errors.New("FATAL requires FATAL_REJECT")
		}
	case "FATAL_REJECT":
		if !v.has("FATAL", "") {
			return errors.New("FATAL_REJECT without FATAL")
		}
	default:
		return errors.New("unknown A* verdict")
	}
	return nil
}

func (v *pcReview) checkEditor(s *sealedPaper, raw []byte) error {
	a := &v.editor
	if novelty.Decode(raw, a) != nil || a.SchemaVersion != paper.EditorAuditSchema || a.Verdict != v.env.Verdict {
		return errors.New("editor schema or verdict mismatch")
	}
	v.resolutions = a.PriorFindingResolutions
	for _, f := range a.Findings {
		if err := v.addFinding(3, f.FindingID, f.Severity, "editorial", f.Detail, f); err != nil {
			return err
		}
	}
	if err := v.visual(s.lint.Pages, a.PageVisualChecks, "editorial"); err != nil {
		return err
	}
	if a.Verdict != "DOWNGRADE_MODE" && a.DowngradeTo != "" {
		return errors.New("unexpected downgrade_to")
	}
	switch a.Verdict {
	case "APPROVE":
		if v.has("FATAL", "") || v.has("MAJOR", "") {
			return errors.New("unresolved editorial FATAL or MAJOR")
		}
	case "REVISE":
	case "DOWNGRADE_MODE":
		return paper.ValidateDowngrade(s.mode.Mode, a.DowngradeTo, s.mode.DowngradeCount)
	default:
		return errors.New("unknown editor verdict")
	}
	return nil
}
