package proof

import (
	"bytes"
	"context"
	"encoding/base64"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"syscall"
	"time"
	"unicode"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
)

var (
	ErrColabPrivacy = errors.New("Colab outbound privacy check failed")
	errDenylist     = errors.New("invalid private denylist")
	privateToken    = regexp.MustCompile(`[0-9A-Za-z\x{00C0}-\x{024F}\x{0400}-\x{04FF}_-]{3,}`)
)

type PrivateHashes map[string]struct{}

// LoadPrivateHygieneHashes follows verify_public_hygiene.py, including the
// distinction between a missing default and an explicitly empty environment.
func LoadPrivateHygieneHashes(flagPath string) (PrivateHashes, error) {
	path, explicit := flagPath, flagPath != ""
	if !explicit {
		path, explicit = os.LookupEnv("AR_PRIVATE_HYGIENE_HASHES")
	}
	if !explicit {
		home, err := os.UserHomeDir()
		if err != nil {
			return nil, errDenylist
		}
		path = filepath.Join(home, ".local/state/autoresearcher/private-hygiene-hashes.txt")
	}
	return loadPrivateHashes(path, !explicit)
}

func loadPrivateHashes(path string, defaultPath bool) (PrivateHashes, error) {
	valid := func(info fs.FileInfo) bool {
		if !info.Mode().IsRegular() || info.Mode().Perm()&0444 == 0 {
			return false
		}
		s := info.Sys().(*syscall.Stat_t)
		return !defaultPath || s.Uid == uint32(os.Geteuid()) && s.Mode&07777 == 0600 && s.Nlink == 1
	}
	before, err := os.Lstat(path)
	if defaultPath && errors.Is(err, syscall.ENOENT) {
		return PrivateHashes{}, nil
	}
	if err != nil || !valid(before) {
		return nil, errDenylist
	}
	f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, errDenylist
	}
	defer f.Close()
	opened, err := f.Stat()
	if err != nil || !valid(opened) || !os.SameFile(before, opened) {
		return nil, errDenylist
	}
	raw, err := io.ReadAll(io.LimitReader(f, toolLimit+1))
	if err != nil || len(raw) > toolLimit || !utf8.Valid(raw) {
		return nil, errDenylist
	}
	// TextIOWrapper defaults to universal newlines. Only blank lines are
	// stripped; a padded hash or an indented comment is malformed.
	text := strings.NewReplacer("\r\n", "\n", "\r", "\n").Replace(string(raw))
	out := PrivateHashes{}
	for line := range strings.SplitSeq(text, "\n") {
		if strings.TrimFunc(line, func(r rune) bool { return unicode.IsSpace(r) || r >= 28 && r <= 31 }) == "" || strings.HasPrefix(line, "#") {
			continue
		}
		if !hash64Pattern.MatchString(line) {
			return nil, errDenylist
		}
		out[line] = struct{}{}
	}
	if len(out) == 0 {
		return nil, errors.New("empty private denylist")
	}
	return out, nil
}

func privateNormalize(text string) (string, error) {
	if len(text) > toolLimit || !utf8.ValidString(text) {
		return "", ErrColabPrivacy
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, "python3", "-I", "-S", "-c", `import sys, unicodedata; sys.stdout.write(unicodedata.normalize("NFKC", sys.stdin.read()).casefold())`)
	cmd.Env = []string{"LC_ALL=C.UTF-8"}
	cmd.Stdin = strings.NewReader(text)
	out := &toolOutput{remaining: toolLimit, cancel: cancel}
	cmd.Stdout, cmd.Stderr = outputStream{out, true}, outputStream{out, false}
	if err := cmd.Run(); err != nil || out.overflow || !utf8.Valid(out.stdout.Bytes()) || out.stdout.Len() == 0 && text != "" {
		return "", ErrColabPrivacy
	}
	return out.stdout.String(), nil
}

func (hashes PrivateHashes) check(text string) error {
	if hashes == nil {
		return errDenylist
	}
	if len(hashes) == 0 {
		return nil
	}
	normalized, err := privateNormalize(text)
	if err != nil {
		return err
	}
	hit := func(word string) bool {
		if utf8.RuneCountInString(word) < 3 {
			return false
		}
		_, ok := hashes[digest([]byte(word))]
		return ok
	}
	for _, token := range privateToken.FindAllString(normalized, -1) {
		if hit(token) {
			return ErrColabPrivacy
		}
		if strings.ContainsAny(token, "-_") {
			for _, part := range strings.FieldsFunc(token, func(r rune) bool { return r == '-' || r == '_' }) {
				if hit(part) {
					return ErrColabPrivacy
				}
			}
		}
	}
	return nil
}

// Only the authenticated SQLite inventory can supply additional names. The
// maps are unexported and never augmented with declarations from a run.
type MathlibAllowlist struct {
	names, namespaces, modules map[string]bool
}

func LoadMathlibAllowlist(ctx context.Context, trustDir, leanRoot string) (*MathlibAllowlist, error) {
	return loadMathlibAllowlist(ctx, trustDir, leanRoot, pinnedEmbeddedModel)
}

func loadMathlibAllowlist(ctx context.Context, trustDir, leanRoot string, spec embedModelSpec) (*MathlibAllowlist, error) {
	policy, err := loadSemanticPolicy(trustDir)
	if err != nil {
		return nil, err
	}
	lean, err := PinDir(leanRoot)
	if err != nil {
		return nil, err
	}
	defer lean.Close()
	pin, err := manifestPin(lean)
	if err != nil {
		return nil, err
	}
	d, err := indexRoot(trustDir, false)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	receipt, err := loadVerifiedSemanticReceipt(trustDir, d, lean, pin, spec, policy)
	if err != nil || !hashes(receipt.LoogleSQLiteSHA256) {
		return nil, ErrColabPrivacy
	}
	name := pin.hash + semanticSQLiteSuffix
	f, key, err := openPrivate(d, name)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	sha, size, err := hashOpenFile(f)
	if err != nil || size != key.size || sha != receipt.LoogleSQLiteSHA256 {
		return nil, ErrColabPrivacy
	}
	db, err := openSQLite(f, true)
	if err != nil {
		return nil, err
	}
	defer db.Close()
	var schema, manifest, rev string
	if err := db.QueryRowContext(ctx, `SELECT schema_version,manifest_sha256,mathlib_rev FROM metadata`).Scan(&schema, &manifest, &rev); err != nil || schema != loogleSchema || manifest != pin.hash || rev != pin.rev {
		return nil, ErrColabPrivacy
	}
	rows, err := db.QueryContext(ctx, `SELECT name,module FROM declarations`)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	a := newMathlibAllowlist()
	n := 0
	for rows.Next() {
		var symbol, module string
		if err := rows.Scan(&symbol, &module); err != nil {
			return nil, err
		}
		n++
		a.add(symbol, module)
	}
	if err := rows.Err(); err != nil {
		return nil, err
	}
	cur, err := manifestPin(lean)
	stat, statErr := f.Stat()
	if n != receipt.RowCount || err != nil || cur != pin || statErr != nil || !key.matches(stat) || d.checkFile(f, name) != nil {
		return nil, ErrColabPrivacy
	}
	return a, ctx.Err()
}

func newMathlibAllowlist() *MathlibAllowlist {
	return &MathlibAllowlist{map[string]bool{}, map[string]bool{"BigOperators": true}, map[string]bool{"Mathlib": true}}
}

func (a *MathlibAllowlist) add(symbol, module string) {
	if strings.HasPrefix(module, "Mathlib.") {
		a.modules[module] = true
		for _, part := range strings.Split(module, ".") {
			a.namespaces[part] = true
		}
	}
	a.names[symbol] = true
	parts := strings.Split(symbol, ".")
	for i := 0; i < len(parts)-1; i++ {
		a.namespaces[parts[i]] = true
		a.namespaces[strings.Join(parts[:i+1], ".")] = true
	}
}

func words(s string) map[string]bool {
	m := map[string]bool{}
	for _, w := range strings.Fields(s) {
		m[w] = true
	}
	return m
}

var (
	leanCore = words(`_ Prop Sort Type True False And Or Not Iff Exists Eq Ne HEq Nat Int Rat Real Bool String Unit Empty Fin Finset Set List Array Option Prod Sum Subtype Function Decidable DecidableEq Inhabited Nonempty Fintype LinearOrder Add CommRing Field ℕ ℤ ℚ ℝ ℂ ℕ₀ NNReal ENNReal Matrix EuclideanSpace PiLp BigOperators
		if then else match with in from show by at only using this of do return as end where calc have suffices obtain rcases intro intros cases constructor apply exact refine assumption trivial rfl simp simpa rw rwa ext congr norm_num ring ring_nf linarith nlinarith positivity omega aesop decide contradiction induction funext unfold dsimp field_simp push_cast norm_cast exact_mod_cast change specialize subst convert use left right classical first all_goals try repeat skip done
		max min abs id fst snd true false Eq.refl And.intro Or.inl Or.inr Nat.succ List.nil List.cons Classical.choice Quot.sound propext`)
	blockedLean    = words(`run_cmd run_elab elab elab_rules macro macro_rules syntax initialize builtin_initialize extern implemented_by unsafe partial partial_fixpoint axiom sorryAx admit native_decide include_str attribute set_option notation infix prefix postfix command_elab term_elab tactic_elab`)
	generatedName  = regexp.MustCompile(`^(?:v[0-9]+|h[0-9]+|ar_goal_0)$`)
	leanIdentifier = regexp.MustCompile(`^[\pL_][\pL\pM\pN_'!?]*(?:\.[\pL_][\pL\pM\pN_'!?]*)*$`)
	leanWord       = regexp.MustCompile(`[\pL_][\pL\pM\pN_'!?]*(?:\.[\pL_][\pL\pM\pN_'!?]*)*`)
)

func (a *MathlibAllowlist) permitted(s string) bool {
	if generatedName.MatchString(s) || blockedLean[s] {
		return false
	}
	return leanCore[s] || a.names[s] || a.namespaces[s]
}

// maskLeanComments preserves byte offsets (also used by the hole-splice
// verifier). Reject unsupported literals rather than guessing which parts of
// an interpolated string are code. An apostrophe inside a name is not a char.
func maskLeanComments(src string) (string, error) {
	if !utf8.ValidString(src) || strings.IndexByte(src, 0) >= 0 {
		return "", ErrColabPrivacy
	}
	b := []byte(src)
	depth, line := 0, false
	for i := 0; i < len(b); {
		if b[i] == '\n' {
			line = false
			i++
			continue
		}
		switch {
		case !line && strings.HasPrefix(src[i:], "/-"):
			depth++
		case !line && depth > 0 && strings.HasPrefix(src[i:], "-/"):
			depth--
		case !line && depth == 0 && strings.HasPrefix(src[i:], "--"):
			line = true
		case line || depth > 0:
			b[i] = ' '
			i++
			continue
		default:
			r, n := utf8.DecodeRuneInString(src[i:])
			if r == '«' || r == '»' || r == '"' || r == '\'' && leanCharLit.MatchString(src[i:]) {
				return "", ErrColabPrivacy
			}
			i += n
			continue
		}
		b[i], b[i+1] = ' ', ' '
		i += 2
	}
	if depth != 0 {
		return "", ErrColabPrivacy
	}
	return string(b), nil
}

// A token's original span is retained so rewriting cannot coalesce adjacent
// operators, change layout-sensitive syntax, or leak any part of an identifier.
type leanToken struct {
	text             string
	start, end, mate int
}

var groupEnds = map[string]string{"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}

func leanTokens(clean string) ([]leanToken, error) {
	var tokens []leanToken
	var stack []int
	for i := 0; i < len(clean); {
		r, n := utf8.DecodeRuneInString(clean[i:])
		if strings.ContainsRune(" \r\n\t", r) {
			i += n
			continue
		}
		start := i
		i += n
		if unicode.IsLetter(r) || r == '_' {
			for i < len(clean) {
				next, size := utf8.DecodeRuneInString(clean[i:])
				if next == '.' {
					ch, _ := utf8.DecodeRuneInString(clean[i+1:])
					if !unicode.IsLetter(ch) && ch != '_' {
						break
					}
				} else if !unicode.IsLetter(next) && !unicode.IsNumber(next) && !unicode.IsMark(next) && !strings.ContainsRune("_'!?", next) {
					break
				}
				i += size
			}
		} else if r >= '0' && r <= '9' {
			for i < len(clean) && clean[i] >= '0' && clean[i] <= '9' {
				i++
			}
		} else if strings.HasPrefix(clean[start:], ":=") || strings.HasPrefix(clean[start:], "=>") {
			i++
		} else if !strings.ContainsRune("()[]{}⟨⟩⦃⦄:;,._+-*/^%|!@?=<>~∀∃∑∏∫λ→←↔⇒↦≥≤≠∧∨¬∈∉⊆⊂⊇⊃∪∩∅∞∣∥√•⁻¹²³ᵀ⊤⊥⌊⌋⌈⌉×∘∂∇⊢±≃≅∼⋅·⊔⊓⊕⇑↑↓", r) {
			return nil, ErrColabPrivacy
		}
		t := leanToken{clean[start:i], start, i, -1}
		if blockedLean[t.text] || len(tokens) >= 16384 || len(stack) > 128 {
			return nil, ErrColabPrivacy
		}
		if groupEnds[t.text] != "" {
			stack = append(stack, len(tokens))
		} else if oneOf(t.text, ")", "]", "}", "⟩", "⦄") {
			if len(stack) == 0 {
				return nil, ErrColabPrivacy
			}
			t.mate = stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if groupEnds[tokens[t.mate].text] != t.text {
				return nil, ErrColabPrivacy
			}
			tokens[t.mate].mate = len(tokens)
		}
		tokens = append(tokens, t)
	}
	if len(stack) != 0 {
		return nil, ErrColabPrivacy
	}
	return tokens, nil
}

// SanitizeMap is host-only. It has no exported fields and is never part of
// the wire request. Each binding gets a globally fresh name, even on shadowing.
type SanitizeMap struct {
	original, generated map[string]string
	ambiguous           map[string]bool
	signature           []string // sanitized declaration tokens after the name, through := by
}

func (m SanitizeMap) record(name, fresh string) {
	m.original[fresh] = name
	if prev := m.generated[name]; prev != "" && prev != fresh {
		m.ambiguous[name] = true
		delete(m.generated, name)
	} else if !m.ambiguous[name] {
		m.generated[name] = fresh
	}
}

type alphaBinding struct{ name, fresh string }
type leanSanitizer struct {
	allow   *MathlibAllowlist
	source  string
	tokens  []leanToken
	scope   []alphaBinding
	mapping SanitizeMap
	v, h    int
}

func (s *leanSanitizer) bind(i int, hypothesis bool) error {
	name := s.tokens[i].text
	if !leanIdentifier.MatchString(name) || strings.Contains(name, ".") || name == "ar_goal_0" || blockedLean[name] {
		return ErrColabPrivacy
	}
	if name == "_" {
		return nil
	}
	var fresh string
	if hypothesis {
		fresh = fmt.Sprintf("h%d", s.h)
		s.h++
	} else {
		fresh = fmt.Sprintf("v%d", s.v)
		s.v++
	}
	s.scope = append(s.scope, alphaBinding{name, fresh})
	s.mapping.record(name, fresh)
	s.tokens[i].text = fresh
	return nil
}

func (s *leanSanitizer) reference(i int) error {
	t := &s.tokens[i]
	if !leanIdentifier.MatchString(t.text) {
		return nil
	}
	base, projection, dotted := strings.Cut(t.text, ".")
	for j := len(s.scope) - 1; j >= 0; j-- {
		if b := s.scope[j]; base == b.name {
			t.text = b.fresh
			if dotted {
				if !s.allow.permitted(projection) {
					return ErrColabPrivacy
				}
				t.text += "." + projection
			}
			return nil
		}
	}
	if !s.allow.permitted(t.text) {
		return ErrColabPrivacy
	}
	return nil
}

func (s *leanSanitizer) find(start, end int, names ...string) int {
	for i := start; i < end; i++ {
		if oneOf(s.tokens[i].text, names...) {
			return i
		}
		if s.tokens[i].mate > i {
			i = s.tokens[i].mate
		}
	}
	return end
}

// Telescope names become visible only after their type has been checked in
// the preceding scope. Anonymous instance arguments have no binder to rename.
func (s *leanSanitizer) binders(start, end int) error {
	if start >= end {
		return ErrColabPrivacy
	}
	for i := start; i < end; {
		if t := s.tokens[i]; t.mate > i {
			if t.mate >= end {
				return ErrColabPrivacy
			}
			if t.text == "[" && s.find(i+1, t.mate, ":") == t.mate {
				if err := s.expr(i+1, t.mate); err != nil {
					return err
				}
			} else if err := s.binders(i+1, t.mate); err != nil {
				return err
			}
			i = t.mate + 1
			continue
		}
		// Domains and bounds, like types, refer to the enclosing scope. In
		// particular neither `in` nor the set in `∑ i in s` is a binder.
		sep := s.find(i, end, ":", "in", "∈", "∉", "<", ">", "≤", "≥", "≠", "=", "⊆", "⊂", "⊇", "⊃", "∣")
		if i == sep {
			return ErrColabPrivacy
		}
		hyp := false
		if sep < end {
			if err := s.expr(sep+1, end); err != nil {
				return err
			}
			hyp = s.tokens[sep].text == ":" && s.find(sep+1, end, "=", "<", ">", "≤", "≥", "≠", "↔", "∧", "∨", "¬", "True", "False") < end
		}
		for j := i; j < sep; j++ {
			if err := s.bind(j, hyp); err != nil {
				return err
			}
		}
		return nil
	}
	return nil
}

func (s *leanSanitizer) expr(start, end int) error {
	base := len(s.scope)
	defer func() { s.scope = s.scope[:base] }()
	if start >= end {
		return ErrColabPrivacy
	}
	for i := start; i < end; i++ {
		t := s.tokens[i]
		switch {
		case t.mate > i:
			if t.mate >= end {
				return ErrColabPrivacy
			}
			if i+1 < t.mate {
				if err := s.expr(i+1, t.mate); err != nil {
					return err
				}
			}
			i = t.mate
		case oneOf(t.text, "∀", "∃", "∑", "∏", "∫", "fun", "λ", "forall"):
			sep := s.find(i+1, end, ",", "=>", "↦")
			if sep >= end-1 {
				return ErrColabPrivacy
			}
			mark := len(s.scope)
			if err := s.binders(i+1, sep); err != nil {
				return err
			}
			limit := end
			if oneOf(t.text, "∑", "∏", "∫") {
				limit = s.find(sep+1, end, "≤", "≥", "<", ">", "=", "≠", "∧", "∨", "→", "↔", ",")
			}
			if err := s.expr(sep+1, limit); err != nil {
				return err
			}
			s.scope = s.scope[:mark]
			i = limit - 1
		case t.text == "let":
			assign := s.find(i+1, end, ":=")
			semi := s.find(assign+1, end, ";")
			if assign >= end || semi >= end-1 || s.expr(assign+1, semi) != nil || s.binders(i+1, assign) != nil {
				return ErrColabPrivacy
			}
			i = semi
		default:
			if t.mate != -1 || oneOf(t.text, "open", "import", "theorem", "lemma", "sorry") {
				return ErrColabPrivacy
			}
			if err := s.reference(i); err != nil {
				return err
			}
		}
	}
	return nil
}

func (s *leanSanitizer) header() error {
	t := s.tokens
	i := 0
	for i < len(t) && oneOf(t[i].text, "open", "import") {
		imp := t[i].text == "import"
		i++
		if !imp && i < len(t) && t[i].text == "scoped" {
			i++
		}
		first := i
		for i < len(t) && !strings.Contains(s.source[t[i-1].end:t[i].start], "\n") {
			if imp && !s.allow.modules[t[i].text] || !imp && !s.allow.namespaces[t[i].text] {
				return ErrColabPrivacy
			}
			i++
		}
		if i == first {
			return ErrColabPrivacy
		}
	}
	end := len(t)
	if end > 0 && t[end-1].text == "sorry" {
		end--
	}
	if i+5 >= end || !oneOf(t[i].text, "theorem", "lemma") || !leanIdentifier.MatchString(t[i+1].text) || t[end-2].text != ":=" || t[end-1].text != "by" {
		return ErrColabPrivacy
	}
	s.mapping.record(t[i+1].text, "ar_goal_0")
	t[i+1].text = "ar_goal_0"
	colon := s.find(i+2, end-2, ":")
	if colon > i+2 {
		if t[i+2].mate < 0 || s.binders(i+2, colon) != nil {
			return ErrColabPrivacy
		}
	}
	if err := s.expr(colon+1, end-2); err != nil {
		return err
	}
	for _, token := range t[i+2 : end] {
		s.mapping.signature = append(s.mapping.signature, token.text)
	}
	return nil
}

func SanitizeLean(header string, allow *MathlibAllowlist) (string, SanitizeMap, error) {
	if allow == nil || len(header) > 128<<10 {
		return "", SanitizeMap{}, ErrColabPrivacy
	}
	clean, err := maskLeanComments(header)
	if err != nil || pathLeak.MatchString(clean) || leaksSecret([]byte(clean)) {
		return "", SanitizeMap{}, ErrColabPrivacy
	}
	if _, bad := verifier.ScanStaticForbidden(clean); len(bad) != 0 {
		return "", SanitizeMap{}, ErrColabPrivacy
	}
	tokens, err := leanTokens(clean)
	s := leanSanitizer{source: clean, tokens: tokens, allow: allow, mapping: SanitizeMap{original: map[string]string{}, generated: map[string]string{}, ambiguous: map[string]bool{}}}
	if err != nil || s.header() != nil {
		return "", SanitizeMap{}, ErrColabPrivacy
	}
	var b strings.Builder
	last := 0
	for _, t := range tokens {
		gap := clean[last:t.start]
		if strings.Contains(gap, "\n") {
			b.WriteByte('\n')
		} else if gap != "" {
			b.WriteByte(' ')
		}
		b.WriteString(t.text)
		last = t.end
	}
	return strings.TrimSpace(b.String()), s.mapping, nil
}

// Frozen upstream Goedel-Prover-V2 chat strings. Only the Lean body and the
// two feedback spans vary. The upstream CoT template has no system message.
const (
	kiminaSystem = "You are an expert in mathematics and proving theorems in Lean 4."
	kiminaPrefix = "Think about and solve the following problem step by step in Lean 4.\n# Formal statement:\n```lean4\n"
	kiminaSuffix = "\n```\n"
	goedelPrefix = "Complete the following Lean 4 code:\n\n```lean4\n"
	goedelSuffix = "```\n\nBefore producing the Lean 4 code to formally prove the given theorem, provide a detailed proof plan outlining the main proof steps and strategies.\nThe plan should highlight key ideas, intermediate lemmas, and proof structures that will guide the construction of the final formal proof."
	repairPrefix = "The proof (Round %d) is not correct. Following is the compilation error message, where we use <error></error> to signal the position of the error.\n\n<error>"
	repairSuffix = "</error>\n\nBefore producing the Lean 4 code to formally prove the given theorem, provide a detailed analysis of the error message."
)

type ColabMessage struct {
	Role    string `json:"role"`
	Content string `json:"content"`
}

type ColabPrompt struct {
	Messages []ColabMessage `json:"messages"`
}

func initialPrompt(goal string) ColabPrompt {
	return ColabPrompt{[]ColabMessage{{"user", goedelPrefix + strings.TrimSuffix(goal, " sorry") + " sorry" + goedelSuffix}}}
}

func ColabPromptFamily(repo string) (string, error) {
	switch repo {
	case "Goedel-LM/Goedel-Prover-V2-32B", "Goedel-LM/Goedel-Prover-V2-8B":
		return "goedel_v2", nil
	case "AI-MO/Kimina-Prover-RL-1.7B":
		return "kimina_v1", nil
	}
	return "", ErrColabPrivacy
}

func initialPromptForFamily(family, goal string) ColabPrompt {
	switch family {
	case "goedel_v2":
		return initialPrompt(goal)
	case "kimina_v1":
		return ColabPrompt{[]ColabMessage{{"system", kiminaSystem}, {"user", kiminaPrefix + strings.TrimSuffix(goal, " sorry") + " sorry" + kiminaSuffix}}}
	}
	return ColabPrompt{}
}

func (p *ColabPrompt) repair(proof, diagnostic string) {
	start := 0
	if len(p.Messages) > 0 && p.Messages[0].Role == "system" {
		start = 1
	}
	round := (len(p.Messages) - start) / 2
	p.Messages = append(p.Messages, ColabMessage{"assistant", proof}, ColabMessage{"user", fmt.Sprintf(repairPrefix, round) + diagnostic + repairSuffix})
}

func validGeneratedProjection(id string, a *MathlibAllowlist, m SanitizeMap) bool {
	base, rest, dotted := strings.Cut(id, ".")
	if !dotted || m.original[base] == "" {
		return false
	}
	for seg := range strings.SplitSeq(rest, ".") {
		if seg == "" || generatedName.MatchString(seg) || !a.permitted(seg) {
			return false
		}
	}
	return true
}

func feedbackWord(id string, a *MathlibAllowlist, m SanitizeMap) bool {
	return a.permitted(id) || m.original[id] != "" || validGeneratedProjection(id, a, m)
}

func feedbackCandidate(text string, a *MathlibAllowlist, m SanitizeMap) string {
	return redactFeedback(text, func(id string) string {
		if feedbackWord(id, a, m) {
			return id
		}
		return "<id>"
	})
}

// A compiler diagnostic uses host names, even if they coincide with a
// public symbol or an already generated name in the candidate's vocabulary.
func feedbackDiagnostic(text string, a *MathlibAllowlist, m SanitizeMap) string {
	return redactFeedback(text, func(id string) string {
		base, rest, dotted := strings.Cut(id, ".")
		if m.ambiguous[base] {
			return "<id>"
		}
		if gen := m.generated[base]; gen != "" {
			if !dotted {
				return gen
			}
			projection := gen + "." + rest
			if !validGeneratedProjection(projection, a, m) {
				return "<id>"
			}
			for seg := range strings.SplitSeq(rest, ".") {
				if m.generated[seg] != "" || m.ambiguous[seg] {
					return "<id>"
				}
			}
			return projection
		}
		if feedbackWord(id, a, m) {
			return id
		}
		return "<id>"
	})
}

func redactFeedback(text string, replace func(string) string) string {
	if len(text) > 8192 || !utf8.ValidString(text) || pathLeak.MatchString(text) || leaksSecret([]byte(text)) {
		return "<id>"
	}
	var b strings.Builder
	last := 0
	for _, loc := range leanWord.FindAllStringIndex(text, -1) {
		punct := text[last:loc[0]]
		b.WriteString(feedbackPunctuation(punct))
		b.WriteString(replace(text[loc[0]:loc[1]]))
		last = loc[1]
	}
	b.WriteString(feedbackPunctuation(text[last:]))
	if b.Len() > 8192 || !nonempty(b.String()) {
		return "<id>"
	}
	return b.String()
}

func feedbackPunctuation(s string) string {
	return strings.Map(func(r rune) rune {
		if strings.ContainsRune(" \n0123456789()[]{}⟨⟩:;,._+-*^=∀∃∑∏→←↔↦≥≤≠∧∨¬∈∉⊆∪∩∅∞∣∥√•⊢↑↓", r) {
			return r
		}
		return ' '
	}, s)
}

func validFeedback(text string, a *MathlibAllowlist, m SanitizeMap) bool {
	if !nonempty(text) || len(text) > 8192 {
		return false
	}
	for _, span := range strings.Split(text, "<id>") {
		for _, id := range leanWord.FindAllString(span, -1) {
			if !feedbackWord(id, a, m) {
				return false
			}
		}
		punct := leanWord.ReplaceAllString(span, "")
		if feedbackPunctuation(punct) != punct {
			return false
		}
	}
	return true
}

var (
	pathLeak = regexp.MustCompile(`(?i)(?:\b[a-z]:[\\/]|\\\\|(?:^|[\s"'(:=])(?:~|\.{1,2})?/[^/\s]|[\w.\-]+/[\w.\-]+|://|\.(?:lean|olean|pem|key|env)\b)`)
	// Keep the pipeline leaksSecret checks here: pipeline itself imports proof.
	colabSecret  = regexp.MustCompile(`(?i)(?:\b(?:api[_.-]?key|(?:openalex|semantic_scholar|crossref|arxiv|alphaxiv)[_.-]?(?:api[_.-]?)?(?:key|token)|access[_.-]?token|refresh[_.-]?token|client[_.-]?secret|authorization|password|token)\b["'\s]*[:=]["'\s]*[^\s"'&,}]+|\bbearer\s+[a-z0-9._~+/-]+|\b(?:sk-[a-z0-9_-]{12,}|gh[pousr]_[a-z0-9]{16,}|github_pat_[a-z0-9_]{20,}|AKIA[0-9A-Z]{16}|AIza[\w-]{30,}|xox[baprs]-[a-z0-9-]{10,})|-----BEGIN [^\n]*PRIVATE KEY-----)`)
	colabEncoded = regexp.MustCompile(`[A-Za-z0-9+/_-]{16,}={0,2}`)
	colabPercent = regexp.MustCompile(`(?:%[a-fA-F0-9]{2})+`)
)

func leaksSecret(data []byte) bool {
	text := string(data)
	for range 3 {
		if colabSecret.MatchString(text) {
			return true
		}
		for _, token := range colabEncoded.FindAllString(text, -1) {
			for _, encoding := range []*base64.Encoding{base64.RawStdEncoding, base64.RawURLEncoding} {
				if raw, err := encoding.DecodeString(strings.TrimRight(token, "=")); err == nil && colabSecret.Match(raw) {
					return true
				}
			}
		}
		decoded := colabPercent.ReplaceAllStringFunc(text, func(s string) string { v, _ := url.PathUnescape(s); return v })
		if decoded == text {
			break
		}
		text = decoded
	}
	return false
}

func between(s, prefix, suffix string) (string, bool) {
	v, ok := strings.CutPrefix(s, prefix)
	if !ok {
		return "", false
	}
	return strings.CutSuffix(v, suffix)
}

// ValidateOutboundPayload checks the actual upload bytes, not a lossy decoded
// approximation. Also scan decoded strings so a JSON escape cannot hide a hit.
func ValidateOutboundPayload(req ColabPrompt, serializedJSON []byte, runID, problemID string, allow *MathlibAllowlist, privateHashes PrivateHashes) error {
	return ValidateOutboundPayloadForFamily("goedel_v2", req, serializedJSON, runID, problemID, allow, privateHashes)
}

func ValidateOutboundPayloadForFamily(family string, req ColabPrompt, serializedJSON []byte, runID, problemID string, allow *MathlibAllowlist, privateHashes PrivateHashes) error {
	raw, err := novelty.Canonical(req)
	msgs := req.Messages
	prefix, suffix := goedelPrefix, goedelSuffix
	switch family {
	case "kimina_v1":
		if len(msgs) == 0 || msgs[0] != (ColabMessage{"system", kiminaSystem}) {
			return ErrColabPrivacy
		}
		msgs, prefix, suffix = msgs[1:], kiminaPrefix, kiminaSuffix
	case "goedel_v2":
	default:
		return ErrColabPrivacy
	}
	n := len(msgs)
	if err != nil || !bytes.Equal(raw, serializedJSON) || len(raw) > toolLimit || !nonempty(runID) || !nonempty(problemID) || n > 7 || n%2 == 0 || msgs[0].Role != "user" {
		return ErrColabPrivacy
	}
	goal, ok := between(msgs[0].Content, prefix, suffix)
	clean, m, err := SanitizeLean(goal, allow)
	if !ok || err != nil || clean != goal || !strings.HasSuffix(goal, "by sorry") {
		return ErrColabPrivacy
	}
	for i := 1; i < n; i += 2 {
		proof, reply := msgs[i], msgs[i+1]
		diag, ok := between(reply.Content, fmt.Sprintf(repairPrefix, i/2), repairSuffix)
		if !ok || proof.Role != "assistant" || reply.Role != "user" || !validFeedback(proof.Content, allow, m) || !validFeedback(diag, allow, m) {
			return ErrColabPrivacy
		}
	}
	var all strings.Builder
	all.Write(raw)
	for _, msg := range req.Messages {
		all.WriteByte('\n')
		all.WriteString(msg.Content)
	}
	text := all.String()
	if strings.Contains(text, runID) || strings.Contains(text, problemID) || pathLeak.MatchString(text) || leaksSecret([]byte(text)) {
		return ErrColabPrivacy
	}
	return privateHashes.check(text)
}

// AppendColabEgress serializes the read/validate/append transaction on the
// permanent log inode. The same transition checks run again during sealing.
func AppendColabEgress(runRoot string, rec ColabEgressRecord) error {
	if err := rec.Validate(); err != nil {
		return err
	}
	d, err := openStage(runRoot, false)
	if err != nil {
		return err
	}
	defer d.Close()
	return appendColabEgress(d, rec)
}

func appendColabEgress(d *PinnedDir, rec ColabEgressRecord) error {
	if err := rec.Validate(); err != nil {
		return err
	}
	return appendLine(d, egressName, func(raw []byte) (any, error) {
		records, err := decodeEgress(raw, rec.RunID)
		if err != nil {
			return nil, err
		}
		_, err = replayColabRecords(d, append(records, rec))
		return rec, err
	})
}

func decodeEgress(raw []byte, runID string) ([]ColabEgressRecord, error) {
	var records []ColabEgressRecord
	for len(raw) > 0 {
		line, rest, ok := bytes.Cut(raw, []byte{'\n'})
		var r ColabEgressRecord
		if !ok || Decode(line, &r) != nil || r.RunID != runID {
			return nil, ErrInvalid
		}
		records = append(records, r)
		raw = rest
	}
	return records, nil
}
