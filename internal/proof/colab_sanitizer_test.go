package proof

import (
	"bytes"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"syscall"
	"testing"

	"autoresearcher/internal/novelty"
)

func TestColabPrivateHashFiles(t *testing.T) {
	home := t.TempDir()
	t.Setenv("HOME", home)
	t.Setenv("AR_PRIVATE_HYGIENE_HASHES", "")
	if _, err := LoadPrivateHygieneHashes(""); err == nil {
		t.Fatal("explicit empty env")
	}
	must(t, os.Unsetenv("AR_PRIVATE_HYGIENE_HASHES"))
	dflt := filepath.Join(home, ".local/state/autoresearcher/private-hygiene-hashes.txt")
	got, err := LoadPrivateHygieneHashes("")
	must(t, err)
	if got == nil || len(got) != 0 {
		t.Fatal("missing default")
	}
	if _, err := LoadPrivateHygieneHashes(dflt); err == nil {
		t.Fatal("missing explicit")
	}
	h := digest([]byte("sensitive"))
	for _, text := range []string{"", "# comment\n  \n", "# ignored\n\n", h + " ", "  #invalid", strings.ToUpper(h), h + "\nnot-a-hash", "\xff"} {
		writeTest(t, dflt, []byte(text))
		for _, name := range []string{"", dflt} {
			if _, err := LoadPrivateHygieneHashes(name); err == nil {
				t.Fatal("accepted empty/malformed file")
			}
		}
	}
	writeTest(t, dflt, []byte("# comment\r\n \r\n"+h+"\r"+h+"\n"))
	for _, mode := range []uint32{0644, 04600, 02600, 01600, 0} {
		must(t, syscall.Chmod(dflt, mode))
		if _, err := LoadPrivateHygieneHashes(""); err == nil {
			t.Fatalf("accepted default %04o", mode)
		}
		_, err := LoadPrivateHygieneHashes(dflt)
		if (err == nil) != (mode != 0) {
			t.Fatalf("explicit mode %04o: %v", mode, err)
		}
	}
	must(t, os.Chmod(dflt, 0600))
	got, err = LoadPrivateHygieneHashes("")
	must(t, err)
	if _, ok := got[h]; len(got) != 1 || !ok {
		t.Fatal("hash parsing")
	}
	alias := filepath.Join(home, "alias")
	must(t, os.Link(dflt, alias))
	if _, err := LoadPrivateHygieneHashes(""); err == nil {
		t.Fatal("accepted default hardlink")
	}
	t.Setenv("AR_PRIVATE_HYGIENE_HASHES", filepath.Join(home, "missing"))
	if _, err := LoadPrivateHygieneHashes(""); err == nil {
		t.Fatal("missing explicit env")
	}
	_, err = LoadPrivateHygieneHashes(alias)
	must(t, err)
	link := filepath.Join(home, "link")
	must(t, os.Symlink(alias, link))
	fifo := filepath.Join(home, "fifo")
	must(t, syscall.Mkfifo(fifo, 0600))
	for _, name := range []string{link, home, fifo} {
		if _, err := LoadPrivateHygieneHashes(name); err == nil {
			t.Fatal("nonregular/symlink accepted")
		}
	}
}

func TestColabPrivateInputAndNormalizationLimits(t *testing.T) {
	path := filepath.Join(t.TempDir(), "denylist")
	prefix := digest([]byte("sensitive")) + "\n#"
	data := prefix + strings.Repeat("x", toolLimit-len(prefix))
	writeTest(t, path, []byte(data))
	_, err := LoadPrivateHygieneHashes(path)
	must(t, err)
	writeTest(t, path, []byte(data+"x"))
	if _, err := LoadPrivateHygieneHashes(path); !errors.Is(err, errDenylist) {
		t.Fatal("oversize denylist accepted", err)
	}
	// NFKC contracts fullwidth letters; casefold expands dotted capital I.
	for _, text := range []string{strings.Repeat("Ａ", toolLimit/3+1), strings.Repeat("İ", toolLimit/2)} {
		if out, err := privateNormalize(text); !errors.Is(err, ErrColabPrivacy) || out != "" {
			t.Fatalf("normalizer quota: input=%d output=%d err=%v", len(text), len(out), err)
		}
	}
}

func TestColabDenylistPythonParity(t *testing.T) {
	text := "ﬁeld ＡＢＣ Straße İSTANBUL АБВ КИР_са Е\u0308ЖИК foo-xy-z_ЯЯ ﬁ_AB-Straße" // mixed alphabets and lengths
	normalized, err := privateNormalize(text)
	must(t, err)
	cmd := exec.Command("python3", "-I", "-S", "-c", `import runpy,sys
ns=runpy.run_path(sys.argv[1]); s=sys.stdin.read()
sys.stdout.write(ns['unicodedata'].normalize('NFKC',s).casefold())`, "../../verification/gates/verify_public_hygiene.py")
	cmd.Stdin = strings.NewReader(text)
	want, err := cmd.Output()
	must(t, err)
	if normalized != string(want) || !strings.Contains(normalized, "field abc strasse i\u0307stanbul") {
		t.Fatal("normalization drift")
	}
	for _, word := range []string{"field", "abc", "strasse", "stanbul", "абв", "кир", "ёжик", "foo-xy-z_яя", "xy", "яя", "fi", "ab", "са", "i", "no-match"} {
		h := digest([]byte(word))
		cmd := exec.Command("python3", "-I", "-S", "-c", `import runpy,sys
ns=runpy.run_path(sys.argv[1]); print(int(bool(list(ns['_private_hits'](sys.stdin.read(),{sys.argv[2]})))))`, "../../verification/gates/verify_public_hygiene.py", h)
		cmd.Stdin = strings.NewReader(text)
		want, err := cmd.Output()
		must(t, err)
		err = PrivateHashes{h: {}}.check(text)
		if (string(want) == "1\n") != errors.Is(err, ErrColabPrivacy) {
			t.Fatal("token parity", word, err)
		}
	}
	t.Setenv("PATH", t.TempDir())
	if err := (PrivateHashes{digest(nil): {}}).check("not empty"); err == nil {
		t.Fatal("normalizer failure opened egress")
	}
}

func TestColabAuthenticatedLoogleAllowlist(t *testing.T) {
	f := buildSemanticFixture(t)
	a, err := loadMathlibAllowlist(t.Context(), f.trust, f.lean, f.spec)
	must(t, err)
	for _, hit := range f.hits {
		if !a.permitted(hit.Name) || a.permitted(hit.Name+".unknownPrivate") {
			t.Fatal("exact symbol membership", hit.Name)
		}
	}
	if _, err := LoadMathlibAllowlist(t.Context(), f.trust, f.lean); err == nil {
		t.Fatal("production accepted a test model pin")
	}
	raw := readTest(t, f.lexPath)
	writeTest(t, f.lexPath, append(raw, 0))
	if _, err := loadMathlibAllowlist(t.Context(), f.trust, f.lean, f.spec); err == nil {
		t.Fatal("changed SQLite database")
	}
	writeTest(t, f.lexPath, raw)
	env := f.envelope
	env.Signature[0] ^= 1
	writeTest(t, f.receiptPath, canonical(t, env))
	if _, err := loadMathlibAllowlist(t.Context(), f.trust, f.lean, f.spec); err == nil {
		t.Fatal("unverified lexical receipt")
	}
}

func colabTestAllowlist() *MathlibAllowlist {
	a := newMathlibAllowlist()
	a.add("Real.sqrt", "Mathlib.Analysis.Real.Sqrt")
	a.add("Nat.add_comm", "Mathlib.Tactic")
	return a
}

func TestColabLeanScopeAndClosedLanguage(t *testing.T) {
	a := colabTestAllowlist()
	positive := []struct{ in, want string }{
		{"theorem name (secret : Nat) : (∀ secret : Nat, secret = secret) ∧ secret = secret := by", "theorem ar_goal_0 (v0 : Nat) : (∀ v1 : Nat, v1 = v1) ∧ v0 = v0 := by"},
		{"theorem n (δ₀ δ₁ : ℝ) (priv : δ₀ ≤ δ₁) : δ₀ ≤ δ₁ := by", "theorem ar_goal_0 (v0 v1 : ℝ) (h0 : v0 ≤ v1) : v0 ≤ v1 := by"},
		{"lemma hidden {α : Type} [inst : Inhabited α] (α₀ : α) : (let α₀ := α₀; α₀) = α₀ := by", "lemma ar_goal_0 {v0 : Type} [v1 : Inhabited v0] (v2 : v0) : (let v3 := v2; v3) = v2 := by"},
		{"import Mathlib.Analysis.Real.Sqrt\nopen Real\ntheorem root (x : ℝ) : Real.sqrt x = Real.sqrt x := by", "import Mathlib.Analysis.Real.Sqrt\nopen Real\ntheorem ar_goal_0 (v0 : ℝ) : Real.sqrt v0 = Real.sqrt v0 := by"},
		{"open scoped BigOperators\ntheorem n (m : ℕ) (z : Fin m → ℝ) : (∑ i : Fin m, z i) ≤ 0 := by", "open scoped BigOperators\ntheorem ar_goal_0 (v0 : ℕ) (v1 : Fin v0 → ℝ) : (∑ v2 : Fin v0, v1 v2) ≤ 0 := by"},
		{"theorem foo (privateX : Nat) (v0 : Nat) : privateX = v0 := by", "theorem ar_goal_0 (v0 : Nat) (v1 : Nat) : v0 = v1 := by"},
		{"theorem n (s : Finset ℕ) : (∑ i in s, i) ≥ 0 := by", "theorem ar_goal_0 (v0 : Finset ℕ) : (∑ v1 in v0, v1) ≥ 0 := by"},
		{"theorem n (s : Finset ℕ) : (∏ s ∈ s, s) ≥ 0 := by", "theorem ar_goal_0 (v0 : Finset ℕ) : (∏ v1 ∈ v0, v1) ≥ 0 := by"},
		{"theorem n : ∀ ε > 0, ∃ δ ≤ ε, δ < ε := by", "theorem ar_goal_0 : ∀ v0 > 0, ∃ v1 ≤ v0, v1 < v0 := by"},
		{"theorem n (x : ℝ) : ∀ x ≥ x, x ≥ 0 := by", "theorem ar_goal_0 (v0 : ℝ) : ∀ v1 ≥ v0, v1 ≥ 0 := by"},
	}
	for _, tc := range positive {
		got, m, err := SanitizeLean(tc.in, a)
		must(t, err)
		if got != tc.want || m.original["ar_goal_0"] == "" {
			t.Fatalf("want %q, got %q", tc.want, got)
		}
		roundtrip, _, err := SanitizeLean(got, a)
		must(t, err)
		if roundtrip != got {
			t.Fatal("not idempotent", got, roundtrip)
		}
	}
	for _, bad := range []string{"v0", "h99", "ar_goal_0", "(∀ privateX : Nat, privateX = privateX) ∧ privateX = 0", "Real.not_a_symbol", "privateRoot.sqrt", "\"raw\"", "'a'", "s!\"{True}\"", "r#\"hidden\"#", "«hidden»", "#eval True", "#check Nat", "#print Nat", "run_cmd", "elab", "macro", "syntax", "initialize", "@[extern]", "implemented_by", "unsafe", "partial", "axiom", "file:///tmp/private", "../private", "/tmp/private", "/- truncated", "\u202e", "₀private", "notAllowed", "/-- comment -/ forbidden"} {
		if _, _, err := SanitizeLean("theorem n : "+bad+" := by", a); err == nil {
			t.Fatal("leak", bad)
		}
	}
	for _, bad := range []string{"(∑ i in privateSet, i) = 0", "∀ ε > hiddenBound, ε > 0", "∀ ε > ε, True", "(∑ i in i, i) = 0", "∀ ε >, True"} {
		if _, _, err := SanitizeLean("theorem n : "+bad+" := by", a); err == nil {
			t.Fatal("invalid or unbound domain", bad)
		}
	}
	for _, prefix := range []string{"open Secret", "import Private", "import Mathlib.Secret", "open Real.Secret", "import Challenge", "open Mathlib.Forged"} {
		if _, _, err := SanitizeLean(prefix+"\ntheorem n : True := by", a); err == nil {
			t.Fatal("untrusted namespace", prefix)
		}
	}
}

func TestColabSegmentedPayloadRounds(t *testing.T) {
	a := colabTestAllowlist()
	header := "import Mathlib\n-- run-private-4711\ntheorem secretCanary (privateX : Nat) /- hidden /- inner -/ more -/ : privateX = privateX := by"
	goal, m, err := SanitizeLean(header, a)
	must(t, err)
	prompt := initialPrompt(goal)
	deny := PrivateHashes{digest([]byte("secretcanary")): {}, digest([]byte("privatex")): {}}
	for round := 0; round <= 3; round++ {
		raw := canonical(t, prompt)
		must(t, ValidateOutboundPayload(prompt, raw, "run-private-4711", "problem-private-57", a, deny))
		for _, v := range []string{"secretCanary", "privateX", "hidden", "inner", "run-private-4711", "problem-private-57"} {
			if bytes.Contains(raw, []byte(v)) {
				t.Fatal("leak", round)
			}
		}
		if round > 0 && (!bytes.Contains(raw, []byte("<error>")) || !bytes.Contains(raw, []byte("<id>"))) {
			t.Fatal("missing sanitized feedback")
		}
		if ValidateOutboundPayload(prompt, append(raw, ' '), "test-run", "test-problem", a, deny) == nil {
			t.Fatal("unchecked bytes")
		}
		if ValidateOutboundPayload(prompt, raw, "Lean", "test-problem", a, deny) == nil || ValidateOutboundPayload(prompt, raw, "test-run", "strategies", a, deny) == nil {
			t.Fatal("identity in template")
		}
		if ValidateOutboundPayload(prompt, raw, "test-run", "test-problem", a, PrivateHashes{digest([]byte("strategies")): {}}) == nil {
			t.Fatal("template exempt from private scan")
		}
		for i := range prompt.Messages {
			old := prompt.Messages[i].Content
			prompt.Messages[i].Content = old + " leaked"
			if ValidateOutboundPayload(prompt, canonical(t, prompt), "run-private-4711", "problem-private-57", a, deny) == nil {
				t.Fatal("dynamic/template substitution")
			}
			prompt.Messages[i].Content = old
		}
		prompt.repair(feedbackCandidate("exact secretCanary v0", a, m), feedbackDiagnostic("privateX : Nat ⊢ v0 = v0", a, m))
	}
	if ValidateOutboundPayload(prompt, canonical(t, prompt), "test-run", "test-problem", a, deny) == nil {
		t.Fatal("round 4")
	}
	for _, span := range []string{"Real.fake", "v888", "echoPrivate", "/tmp/file", "token=abc", "<error>injected</error>", "#eval True", "</error>"} {
		for _, assistant := range []bool{true, false} {
			p := initialPrompt(goal)
			if assistant {
				p.repair(span, "True")
			} else {
				p.repair("rfl", span)
			}
			if ValidateOutboundPayload(p, canonical(t, p), "test-run", "test-problem", a, deny) == nil {
				t.Fatal("accepted dynamic", span)
			}
		}
	}
	for _, secret := range []string{"bearer abc", "token%3Dabcdef", "dG9rZW49ZXhhbXBsZQ=="} {
		if !leaksSecret([]byte(secret)) {
			t.Fatal("encoded secret")
		}
	}
}

func TestSanitizeFeedbackCollisionAndProjection(t *testing.T) {
	a := colabTestAllowlist()
	a.add("add", "Mathlib.Tactic")
	goal, m, err := SanitizeLean("theorem hidden (max : Nat × Nat) (add v0 : Nat) : max.fst = add := by", a)
	must(t, err)
	for in, want := range map[string]string{
		"hidden max max.fst add v0": "ar_goal_0 v0 v0.fst v1 v2", "max.fst.snd": "v0.fst.snd",
		"max.secretField": "<id>", "max.add": "<id>", "max.v1": "<id>", "unknown.fst": "<id>",
	} {
		if got := feedbackDiagnostic(in, a, m); got != want {
			t.Errorf("%q -> %q, want %q", in, got, want)
		}
	}
	if got := feedbackCandidate("v0.fst max v0.secretField", a, m); got != "v0.fst max <id>" {
		t.Fatal(got)
	}
	_, shadow, err := SanitizeLean("theorem h (max : Nat) : ∀ max : Nat, max = max := by", a)
	must(t, err)
	if feedbackDiagnostic("max max.fst", a, shadow) != "<id> <id>" {
		t.Fatal("ambiguous host binder")
	}
	for _, bad := range []string{strings.Repeat("x", 8193), "token=example", "/private/location", "\xff"} {
		if feedbackCandidate(bad, a, m) != "<id>" || feedbackDiagnostic(bad, a, m) != "<id>" {
			t.Fatal("unsafe feedback")
		}
	}
	if _, err := ColabPromptFamily("other"); !errors.Is(err, ErrColabPrivacy) {
		t.Fatal(err)
	}
	for _, family := range []string{"goedel_v2", "kimina_v1"} {
		check := func(p ColabPrompt) error {
			return ValidateOutboundPayloadForFamily(family, p, canonical(t, p), "run-private", "problem-private", a, PrivateHashes{})
		}
		p := initialPromptForFamily(family, goal)
		must(t, check(p))
		if family == "kimina_v1" {
			if p.Messages[0].Content != kiminaSystem || p.Messages[1].Content != kiminaPrefix+goal+" sorry"+kiminaSuffix {
				t.Fatal(p)
			}
			p.Messages[0].Content += "!"
			if check(p) == nil {
				t.Fatal("system substitution")
			}
			p.Messages[0].Content = kiminaSystem
		}
		for round := range 3 {
			p.repair(feedbackCandidate("exact v0.fst", a, m), feedbackDiagnostic("max.fst", a, m))
			if !strings.Contains(p.Messages[len(p.Messages)-1].Content, "Round "+string(rune('0'+round))) {
				t.Fatal(p)
			}
			must(t, check(p))
		}
		p.repair("rfl", "True")
		if check(p) == nil {
			t.Fatal("extra round")
		}
		for _, bad := range []string{"v0.secretField", "v0.v1", "unknown.fst", "v99.fst", strings.Repeat("1", 8193)} {
			p = initialPromptForFamily(family, goal)
			p.repair("rfl", bad)
			if check(p) == nil {
				t.Fatal("projection accepted", bad)
			}
		}
	}
}

func TestAppendColabEgressIsLocked(t *testing.T) {
	f := newPortfolioFixture(t)
	i := vectorIntent(t)
	var wg sync.WaitGroup
	errs := make(chan error, 8)
	for range cap(errs) {
		wg.Go(func() { errs <- AppendColabEgress(f.root, i) })
	}
	wg.Wait()
	close(errs)
	n := 0
	for err := range errs {
		if err == nil {
			n++
		}
	}
	if n != 1 {
		t.Fatal("racing intents", n)
	}
	for _, change := range []func(*ColabEgressRecord){func(r *ColabEgressRecord) { r.PromptSHA256 = "" }, func(r *ColabEgressRecord) { r.WorkerScriptSHA256 = digest(nil) }} {
		c := vectorComplete(i, "")
		change(&c)
		c.EgressEventSHA256 = c.EventDigest()
		if AppendColabEgress(f.root, c) == nil {
			t.Fatal("missing outbound pin")
		}
	}
	must(t, AppendColabEgress(f.root, vectorComplete(i, "")))
	must(t, AppendColabEgress(f.root, vectorSettlement(i)))
	if AppendColabEgress(f.root, vectorSettlement(i)) == nil {
		t.Fatal("duplicate settlement")
	}
	var r ColabEgressRecord
	must(t, novelty.Decode(canonical(t, i), &r))
}
