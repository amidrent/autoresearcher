package proof

import (
	"bytes"
	"context"
	"errors"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/novelty"
)

const (
	leafFile   = "Solution/Main.lean"
	oneLeaf    = "import Challenge\ntheorem answer : True := by sorry\n"
	leafHeader = "theorem answer : True := by"
	sharedLeaf = "import Challenge\ntheorem answer : True ∧ True := by\n  constructor\n  · sorry\n  · sorry\n"
)

func TestColabWorkerScriptSHA256MatchesRepo(t *testing.T) {
	repo, err := filepath.Abs("../..")
	must(t, err)
	worker, err := pinnedColabWorker(repo)
	must(t, err)
	if ColabWorkerScriptSHA256 != digest(worker) || colabWorkerScriptSHA256 != ColabWorkerScriptSHA256 {
		t.Fatal("script pin drift")
	}
	dir := t.TempDir()
	path := filepath.Join(dir, "scripts/ar-colab-worker.py")
	writeTest(t, path, append(bytes.Clone(worker), '\n'))
	if _, err := pinnedColabWorker(dir); err == nil {
		t.Fatal("changed script")
	}
	must(t, os.Remove(path))
	must(t, os.Symlink(filepath.Join(repo, "scripts/ar-colab-worker.py"), path))
	if _, err := pinnedColabWorker(dir); err == nil {
		t.Fatal("symlink script")
	}
	_, err = leafAuditor(ToolRuntime{RepoRoot: repo})
	must(t, err)
}

func leafOptions(t *testing.T, root, src, header string, k int) LeafVerifyOptions {
	t.Helper()
	must(t, InitProofLogs(root))
	writeTest(t, filepath.Join(root, "01_intake/Challenge.lean"), []byte(testChallenge))
	writeTest(t, leafPath(root), []byte(src))
	holes, err := originalHoles([]byte(src))
	must(t, err)
	scan := fixtureScanner(t)
	isolated, err := scan(t.Context(), map[string]string{leafFile: header + " trivial\n"})
	must(t, err)
	branch, err := scan(t.Context(), map[string]string{leafFile: src})
	must(t, err)
	if len(isolated) != 1 || len(branch) == 0 {
		t.Fatal("headers", isolated, branch)
	}
	var target string
	for _, h := range branch {
		if h.Name == isolated[0].Name {
			target = digest([]byte(h.Statement))
		}
	}
	model := pinnedMatrix.Models["goedel_v2_8b"]
	return LeafVerifyOptions{
		Screen: HelperScreenOptions{RunRoot: root, BranchID: "b01", TargetDecl: isolated[0].Name, TargetStatementSHA256: target},
		Budget: testBudget(t, t.TempDir()), ChallengeSHA256: digest([]byte(testChallenge)), RunID: "run-leaf", CallID: "testleaf1",
		Obligation:      LeafObligation{BranchID: "b01", NodeID: "testnode", NodeRevision: 1, LeafDecl: isolated[0].Name, SourceFile: leafFile, SourceSHA256: digest([]byte(src)), HoleStart: holes[k].start, HoleEnd: holes[k].end, HeaderSource: header, GoalSHA256: digest([]byte(isolated[0].Statement))},
		CandidateTactic: "trivial", ModelRepo: model.HFRepo, ModelRevisionSHA: model.HFRevisionSHA, GPU: "L4", EffectiveDtype: "fp8_per_tensor",
	}
}
func leafPath(root string) string { return filepath.Join(root, proofDir, ".branches/b01", leafFile) }
func fixtureLeafGate(t *testing.T, o LeafVerifyOptions) leafScreen {
	t.Helper()
	g := newHelperGate(o.Screen)
	g.static = fixtureScanner(t)
	g.check = fixtureCheck
	return leafScreen{g, func(ctx context.Context, opts HelperScreenOptions, files map[string][]byte) (ScreenedSolution, error) {
		g.opts = opts
		return g.snapshot(ctx, files)
	}}
}

func TestLeafStructuredDiagnosticsAndSpanIdentity(t *testing.T) {
	// Actual Lean 4.35 --json records, including multiline diagnostic text.
	raw := `{"caption":"","data":"declaration uses ` + "`sorry`" + `","endPos":{"column":9,"line":1},"fileName":"/workspace/Solution/Main.lean","isSilent":false,"keepFullRange":false,"kind":"hasSorry","pos":{"column":8,"line":1},"severity":"warning"}
{"caption":"","data":"Type mismatch\n  False\nhas type\n  Prop","fileName":"/workspace/Solution/Main.lean","pos":{"column":23,"line":4},"severity":"error"}`
	diags, err := parseLeanDiagnostics([]byte(raw))
	must(t, err)
	if len(diags) != 2 || diags[1].File != leafFile || diags[1].Line != 4 || diags[1].Column != 23 || !strings.Contains(diags[1].Message, "\n  False") || leafDiagnosticsOK(diags, nil, false) {
		t.Fatal(diags)
	}
	diags, err = parseLeanDiagnostics([]byte("/workspace/Solution/Main.lean:8:0: error: unknown identifier\n  localName\n"))
	must(t, err)
	if len(diags) != 1 || diags[0].Message != "unknown identifier\n  localName" {
		t.Fatal(diags)
	}
	for _, s := range []string{"{", "unexpected diagnostic", `{"severity":"error"}`} {
		if _, err := parseLeanDiagnostics([]byte(s)); err == nil {
			t.Fatal("open parser")
		}
	}
	src := []byte("/- sorry /- sorry -/ -/\ntheorem a : True := by sorry -- sorry\ntheorem b : True := by sorry\ntheorem c : True := by sorry\n")
	holes, err := originalHoles(src)
	must(t, err)
	if len(holes) != 3 {
		t.Fatal(holes)
	}
	ob := LeafObligation{HoleStart: holes[1].start, HoleEnd: holes[1].end, SourceSHA256: digest(src)}
	_, got, err := checkedSplice(src, ob, "exact True.intro")
	must(t, err)
	if len(got) != 2 || got[0] != holes[0] || got[1].start != holes[2].start+len("exact True.intro")-5 {
		t.Fatal(got)
	}
	// One new sorry plus a comment swallowing the original last hole has
	// the correct count, but the surviving byte spans are not the originals.
	if _, _, err := checkedSplice(src, ob, "sorry /-"); err == nil {
		t.Fatal("count-only check")
	}
	ob.HoleStart++
	ob.HoleEnd++
	if _, _, err := checkedSplice(src, ob, "trivial"); err == nil {
		t.Fatal("wrong hole accepted")
	}
}

func TestLeafRejectsCommentsAndCommandsBeforeCompilation(t *testing.T) {
	src := "import Challenge\ntheorem answer : True := by sorry; exact False\n"
	o := leafOptions(t, t.TempDir(), src, leafHeader, 0)
	bad := []string{"trivial -- ", "trivial /- ", "trivial -/", "trivial /- note -/", "trivial\n#exit", "trivial\n@[simp]",
		"trivial\n@ [simp]", "trivial\nend", "trivial\ntheorem bogus : True := trivial"}
	for _, keyword := range strings.Fields(`#check #print #eval #reduce #guard #lint private protected public nonrec
		lemma def abbrev example instance structure class inductive axiom opaque namespace section open variable universe
		import export attribute set_option local scoped macro syntax elab notation infix prefix postfix declare_syntax_cat
		run_cmd initialize deriving`) {
		bad = append(bad, "trivial\n  "+keyword)
	}
	for _, tactic := range bad {
		o.CandidateTactic = tactic
		out, err := VerifyBranchLeaf(t.Context(), o)
		if !errors.Is(err, ErrLeafRejected) || out.AttemptedCompile || out.AssembledSource != nil {
			t.Errorf("accepted or attempted %q: %v", tactic, err)
		}
	}
	if string(readTest(t, leafPath(o.Screen.RunRoot))) != src {
		t.Fatal("rejected tactic mutated the branch")
	}
}

func TestLeafRejectsTokensFormedAcrossSplice(t *testing.T) {
	for _, tc := range []struct{ tactic, suffix string }{{"trivial -", "- exact False"}, {"trivial @", "[simp]"}} {
		src := []byte(leafHeader + " sorry" + tc.suffix + "\n")
		start := bytes.Index(src, []byte("sorry"))
		ob := LeafObligation{HoleStart: start, HoleEnd: start + len("sorry"), SourceSHA256: digest(src)}
		if _, _, err := checkedSplice(src, ob, tc.tactic); !errors.Is(err, ErrLeafRejected) {
			t.Errorf("accepted joined token %q: %v", tc.tactic+tc.suffix, err)
		}
	}
}

func TestCandidateBodyAllowsModelLocalBindersAndRejectsSelfReference(t *testing.T) {
	names := SanitizeMap{original: map[string]string{"v0": "x", "v1": "y", "h0": "hx"}}
	const model = `theorem ar_goal_0 (v0 v1 : Nat) (h0 : v0 < v1) : v0 ≤ v1 := by
  have h1 : v0 < v1 := h0
  have h2 : v0 ≤ v1 := h0.le
  let v5 := v1
  have h3 : v0 ≤ v5 := h2
  exact h3`
	const want = `have h1 : x < y := hx
have h2 : x ≤ y := hx.le
let v5 := y
have h3 : x ≤ v5 := h2
exact h3`
	body, _, err := candidateBody(model, names)
	must(t, err)
	if body != want {
		t.Fatalf("restored body = %q, want %q", body, want)
	}
	for _, ref := range []string{"ar_goal_0", "ar_goal_0.mp"} {
		if _, _, err := candidateBody("by exact "+ref, names); !errors.Is(err, ErrInvalid) {
			t.Errorf("self-reference %q: got %v, want ErrInvalid", ref, err)
		}
	}
}

func TestLeafMultilineLayoutAndEmptyAxioms(t *testing.T) {
	o := leafOptions(t, t.TempDir(), sharedLeaf, leafHeader, 0)
	model := "```lean4\ntheorem ar_goal_0 : True := by\n  have h : True := by\n    trivial\n  exact h\n```"
	body, _, err := candidateBody(model, SanitizeMap{})
	must(t, err)
	if body != "have h : True := by\n  trivial\nexact h" {
		t.Fatalf("model block margin: %q", body)
	}
	o.CandidateTactic = body
	want := strings.Replace(sharedLeaf, "sorry", "have h : True := by\n      trivial\n    exact h", 1)
	out, err := verifyBranchLeaf(t.Context(), o, fixtureLeafGate(t, o), func(_ context.Context, _ LeafVerifyOptions, _ []byte, q leafCheck) ([]LeanDiagnostic, []string, error) {
		if q.expected != nil && !bytes.Contains(q.files["Solution/ARLeaf.lean"], []byte("\n  have h : True := by\n    trivial\n  exact h\n")) {
			t.Fatal("incorrect isolated indentation")
		}
		return nil, nil, nil
	})
	must(t, err)
	if string(out.AssembledSource) != want || out.Receipt.SorryAfter != 1 || out.Receipt.CandidateSHA256 != digest([]byte(o.CandidateTactic)) {
		t.Fatalf("wrong multiline splice: %q", out.AssembledSource)
	}
	if out.Receipt.Axioms == nil || !bytes.Contains(canonical(t, out.Receipt), []byte(`"axioms":[]`)) {
		t.Fatal("empty axiom set must be an array")
	}
}

func TestLeafBothChecksAndPartialBranches(t *testing.T) {
	separate := "import Challenge\ntheorem answer : True := by sorry\ntheorem later (x : ℝ) : x = x := by sorry\n"
	letHeader := "theorem answer {α : Type} [Inhabited α] (x : α) : (let y := x; y) = x := by"
	for _, tc := range []struct {
		name, src, header, tactic string
		k, warning                int
		bad                       bool
	}{
		{"single", oneLeaf, leafHeader, "trivial", 0, 0, false},
		{"separate", separate, leafHeader, "trivial", 0, 3, false},
		{"same-first", sharedLeaf, leafHeader, "trivial", 0, 2, false},
		{"same-last", sharedLeaf, leafHeader, "trivial", 1, 2, false},
		{"let-instance", letHeader + " sorry\n", letHeader, "rfl", 0, 0, false},
		{"warning-on-solved", separate, leafHeader, "trivial", 0, 2, true},
		{"warning-on-challenge", sharedLeaf, leafHeader, "trivial", 0, -1, true},
		{"post-splice-error", oneLeaf, leafHeader, "trivial", 0, -2, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			o := leafOptions(t, t.TempDir(), tc.src, tc.header, tc.k)
			o.CandidateTactic = tc.tactic
			var checks int
			compile := func(_ context.Context, _ LeafVerifyOptions, challenge []byte, check leafCheck) ([]LeanDiagnostic, []string, error) {
				checks++
				if string(challenge) != testChallenge || !bytes.Equal(readTest(t, leafPath(o.Screen.RunRoot)), []byte(tc.src)) {
					t.Fatal("mutated trial")
				}
				if checks == 1 {
					if !bytes.Contains(check.expected, []byte("def V6Expected")) || !bytes.Contains(check.files["Solution/ARLeaf.lean"], []byte("by\n  "+tc.tactic)) {
						t.Fatal("isolated header")
					}
					if tc.name == "let-instance" && !bytes.Contains(check.expected, []byte("[Inhabited α]")) {
						t.Fatal("lost instance")
					}
					return nil, []string{"propext"}, nil
				}
				if !bytes.Equal(check.files[leafFile], spliceLeaf([]byte(tc.src), o.Obligation, tc.tactic)) {
					t.Fatal("wrong assembled bytes")
				}
				switch tc.warning {
				case -1:
					return []LeanDiagnostic{{"Challenge.lean", 2, 8, "warning", "declaration uses `sorry`"}}, nil, nil
				case -2:
					return []LeanDiagnostic{{leafFile, 2, 8, "error", "Type mismatch"}}, nil, nil
				case 0:
					return nil, []string{"Classical.choice"}, nil
				}
				return []LeanDiagnostic{{leafFile, tc.warning, 8, "warning", "declaration uses `sorry`"}}, nil, nil
			}
			result, err := verifyBranchLeaf(t.Context(), o, fixtureLeafGate(t, o), compile)
			if checks != 2 || tc.bad != errors.Is(err, ErrLeafRejected) || err != nil && !tc.bad {
				t.Fatal(checks, err)
			}
			if string(readTest(t, leafPath(o.Screen.RunRoot))) != tc.src {
				t.Fatal("verification wrote branch")
			}
			if tc.bad {
				if result.Receipt.AssembledPassed || result.AssembledSource != nil {
					t.Fatal("credited failed Check 2")
				}
				return
			}
			a := result.Receipt
			must(t, a.Validate())
			if a.SorryAfter != strings.Count(tc.src, "sorry")-1 || digest(result.AssembledSource) != a.AssembledFileSHA256 || a.CandidateSHA256 != digest([]byte(tc.tactic)) || bytes.Contains(canonical(t, a), []byte("egress_event_sha256")) {
				t.Fatal(a)
			}
		})
	}
}

func TestLeafRejectsStaleSourceWrongGoalAndUnsafeCandidates(t *testing.T) {
	o := leafOptions(t, t.TempDir(), oneLeaf, leafHeader, 0)
	g := fixtureLeafGate(t, o)
	for _, change := range []func(*LeafVerifyOptions){
		func(o *LeafVerifyOptions) { o.Obligation.SourceSHA256 = digest(nil) }, func(o *LeafVerifyOptions) { o.Obligation.GoalSHA256 = digest(nil) },
		func(o *LeafVerifyOptions) { o.Obligation.LeafDecl = "elsewhere" }, func(o *LeafVerifyOptions) { o.Obligation.BranchID = "fast_pass" },
		func(o *LeafVerifyOptions) { o.CandidateTactic = "sorry" }, func(o *LeafVerifyOptions) { o.CandidateTactic = "trivial\naxiom gotcha : False" },
		func(o *LeafVerifyOptions) { o.CandidateTactic = "trivial\ntheorem injected : True := by trivial" }, func(o *LeafVerifyOptions) { o.CandidateTactic = "native_decide" },
	} {
		v := o
		change(&v)
		result, err := verifyBranchLeaf(t.Context(), v, g, func(context.Context, LeafVerifyOptions, []byte, leafCheck) ([]LeanDiagnostic, []string, error) {
			t.Fatal("unexpected compile")
			return nil, nil, nil
		})
		if err == nil || result.Receipt.IsolatedPassed {
			t.Fatal("unsafe leaf accepted")
		}
	}
}

// With a host Lean cache, exercise the real bwrap, compiler, pure-data
// comparator and leanchecker. Offline CI runs the same two-check state machine
// with the CLI boundary replaced, as it cannot nest PID namespaces.
func TestLeafRealDomainB(t *testing.T) {
	lean := os.Getenv("AR_V6_TEST_LEAN_ROOT")
	if lean == "" {
		t.Skip("requires pinned host Lean cache")
	}
	letHeader := "theorem answer {α : Type} [Inhabited α] (x : α) : (let y := x; y) = x := by"
	for _, tc := range []struct{ name, src, header, tactic string }{
		{"single", oneLeaf, leafHeader, "trivial"},
		{"diagnostic", oneLeaf, leafHeader, "exact False"},
		{"same", sharedLeaf, leafHeader, "trivial"},
		{"multiline", sharedLeaf, leafHeader, "have h : True := by\n  trivial\nexact h"},
		{"inline-multiline", oneLeaf, leafHeader, "have h : True := by\n  trivial\nexact h"},
		{"separate", oneLeaf + "theorem later : True := by sorry\n", leafHeader, "trivial"},
		{"post-splice", "import Challenge\ntheorem answer : False := by sorry\n", leafHeader, "trivial"},
		{"instance", letHeader + " sorry\n", letHeader, "rfl"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			o := leafOptions(t, t.TempDir(), tc.src, tc.header, 0)
			o.Screen.Falsifier.Runtime = ToolRuntime{RuntimeRoot: filepath.Dir(filepath.Dir(lean))}
			o.CandidateTactic = tc.tactic
			out, err := VerifyBranchLeaf(t.Context(), o)
			if tc.name == "post-splice" {
				if !errors.Is(err, ErrLeafRejected) || len(out.Diagnostics) == 0 || out.Diagnostics[0].File != leafFile ||
					out.Receipt.AssembledPassed || string(readTest(t, leafPath(o.Screen.RunRoot))) != tc.src {
					t.Fatal(err, out.Diagnostics)
				}
			} else if tc.name == "diagnostic" {
				if !errors.Is(err, ErrLeafRejected) || len(out.Diagnostics) == 0 || !strings.Contains(out.Diagnostics[0].Message, "Type mismatch") {
					t.Fatal(err, out.Diagnostics)
				}
			} else if err != nil || out.Receipt.Validate() != nil {
				t.Fatal(err, out.Diagnostics)
			}
		})
	}
}

func TestLeafKiminaFinalAnswer(t *testing.T) {
	_, names, err := SanitizeLean("theorem answer (privateX : Nat) : privateX = privateX := by", colabTestAllowlist())
	must(t, err)
	const proof = "theorem ar_goal_0 (v0 : Nat) : v0 = v0 := by\n  have h : v0 = v0 := rfl\n  exact h"
	fence := func(src string) string { return "```lean4\n" + src + "\n```" }
	draft := fence(proof)
	final := fence("import Mathlib\nimport Mathlib.Tactic\n/- comment -/\n" + proof)
	for _, text := range []string{final, "<think>\n" + draft + "\n</think>\n\n" + final, draft + "\n</think>\n" + final, fence("sorry") + "\n" + strings.ReplaceAll(strings.Replace(final, "lean4", "lean", 1), "theorem", "lemma")} {
		body, echo, err := candidateBodyForFamily("kimina_v1", text, names)
		must(t, err)
		if echo != "have h : v0 = v0 := rfl\nexact h" || body != strings.ReplaceAll(echo, "v0", "privateX") {
			t.Fatal(body, echo)
		}
	}
	bad := []string{proof, "<think>\n" + draft + "\n</think>\nprose", draft + "\n</think>\nstill thinking", "<think>\n" + draft, "</think>\n<think>\n" + final, final + "\n```lean4\n", "```lean4\n" + proof, fence("by trivial"), fence("theorem ar_goal_0 : True := by trivial"), fence(proof + "\naxiom lie : False"), fence(proof + "\nlemma extra : True := by trivial"), fence(proof + "\n#check True"), fence(proof + "\n  sorry"), fence(proof + "\n  exact ar_goal_0"), "\xff" + draft, strings.Repeat("x", 128<<10) + draft}
	for _, cmd := range []string{"axiom a : False", "def x := 1", "macro bad", "opaque foo", "elab x", "set_option pp.all true", "open Real", "#check True", "@[simp]", "lemma extra : True := by trivial"} {
		bad = append(bad, fence(cmd+"\n"+proof))
	}
	for i, text := range bad {
		if _, _, err := candidateBodyForFamily("kimina_v1", text, names); !errors.Is(err, ErrInvalid) {
			t.Errorf("accepted malformed answer %d", i)
		}
	}
}

func TestLeafKiminaCascadeAndBoundedFailure(t *testing.T) {
	for _, mode := range []string{"success", "timeout", "overflow", "privacy"} {
		t.Run(mode, func(t *testing.T) {
			r := newColabRig(t, "", "run-kimina")
			o := leafOptions(t, r.c.opts.RunRoot, oneLeaf, leafHeader, 0)
			p := &LeafProver{controller: r.c, allow: colabTestAllowlist(), hashes: PrivateHashes{}}
			r.newFailure = []string{assignmentFailure}
			r.batches = [][]string{{"</think>\n```lean4\nimport Mathlib\ntheorem ar_goal_0 : True := by\n  trivial\n```"}}
			if mode == "privacy" {
				p.hashes[digest([]byte("expert"))] = struct{}{}
			}
			p.verify = func(ctx context.Context, v LeafVerifyOptions) (LeafVerifyResult, error) {
				return verifyBranchLeaf(ctx, v, fixtureLeafGate(t, v), func(context.Context, LeafVerifyOptions, []byte, leafCheck) ([]LeanDiagnostic, []string, error) {
					return nil, nil, nil
				})
			}
			r.c.invoke = func(ctx context.Context, op string, args ...string) ([]byte, error) {
				if op == "exec" && strings.HasSuffix(args[len(args)-1], "generate.py") {
					if mode == "timeout" {
						return nil, context.DeadlineExceeded
					}
					if mode == "overflow" {
						return []byte("ValueError: prompt exceeds max_model_len"), errors.New("failed")
					}
				}
				return r.invoke(ctx, op, args...)
			}
			result, err := p.Prove(t.Context(), o)
			if mode == "privacy" {
				if !errors.Is(err, ErrColabPrivacy) || len(r.calls) != 0 {
					t.Fatal(err, r.calls)
				}
				return
			}
			if err != nil || result.Receipt.AssembledPassed != (mode == "success") {
				t.Fatal(err, result)
			}
			r.advance(time.Minute)
			must(t, p.Close())
			rows, err := r.events()
			must(t, err)
			if !slices.Equal(r.gpus, []string{"L4", "T4"}) || len(r.payloads) != 1 || !bytes.Contains(r.payloads[0], []byte(kiminaSystem)) || len(rows) != 3 || rows[0].Phase != "intent" || rows[1].Phase != "complete" || rows[1].Round != 0 || rows[2].Phase != "session_settled" || rows[2].SessionCUMilli != 25 || rows[2].WorkerScriptSHA256 != "" {
				t.Fatal(r.calls, rows)
			}
			if mode != "success" && (rows[1].CandidatesReturned != 0 || rows[1].CandidatesVerified != 0) {
				t.Fatal(rows[1])
			}
			models, err := ColabAttributions(r.c.opts.RunRoot, r.c.opts.Authority, r.c.opts.Problem.RunID)
			must(t, err)
			if len(models) != 1 || models[0].Calls != 1 || models[0].GPU != "T4" || models[0].EffectiveDtype != "float16" {
				t.Fatal(models)
			}
		})
	}
}

func TestLeafProverDeterministicRepairReuseAndPublication(t *testing.T) {
	r := newColabRig(t, "", "run-prove")
	c := r.c
	src := "import Challenge\n-- hostCanary\ntheorem answer : True := by sorry\n"
	o := leafOptions(t, c.opts.RunRoot, src, "/- hostCanary -/ theorem answer : True := by", 0)
	p := &LeafProver{controller: c, allow: colabTestAllowlist(), hashes: PrivateHashes{digest([]byte("hostcanary")): {}}}
	r.batches = [][]string{{"sorry", "exact False", "wrongTactic"}, {"axiom bad : False", "```lean4\ntheorem ar_goal_0 : True := by\n  trivial\n```", "unreached"}, {"trivial", "unreached"}}
	var attempts [][2]int
	p.verify = func(ctx context.Context, v LeafVerifyOptions) (LeafVerifyResult, error) {
		attempts = append(attempts, [2]int{v.Round, v.CandidateIndex})
		return verifyBranchLeaf(ctx, v, fixtureLeafGate(t, v), func(_ context.Context, _ LeafVerifyOptions, _ []byte, q leafCheck) ([]LeanDiagnostic, []string, error) {
			if v.CandidateTactic == "unreached" {
				t.Fatal("continued after winner")
			}
			if v.CandidateTactic != "trivial" && q.expected == nil {
				return []LeanDiagnostic{{leafFile, 2, 0, "error", "hostCanary expected True"}}, nil, ErrLeafRejected
			}
			return nil, []string{}, nil
		})
	}
	result, err := p.Prove(t.Context(), o)
	must(t, err)
	if !result.Receipt.AssembledPassed || !slices.Equal(attempts, [][2]int{{0, 1}, {0, 2}, {1, 1}}) {
		t.Fatal(attempts, result)
	}
	if !bytes.Equal(result.AssembledSource, readTest(t, leafPath(c.opts.RunRoot))) {
		t.Fatal("not applied")
	}
	rows, err := r.events()
	must(t, err)
	if len(rows) != 4 || rows[1].CandidatesVerified != 0 || rows[1].CandidatesAttemptedCompile != 2 || rows[3].CandidatesReturned != 16 || rows[3].CandidatesStaticallyRejected != 1 || *rows[3].SelectedCandidateIndex != 1 || rows[3].CandidatesAttemptedCompile != 1 {
		t.Fatal(rows)
	}
	complete := rows[3]
	receipt := readTest(t, filepath.Join(c.opts.RunRoot, proofDir, leafAuditDir, complete.LocalAuditReceiptSHA256+".json"))
	if !bytes.Equal(receipt, canonical(t, result.Receipt)) || digest(receipt) != complete.LocalAuditReceiptSHA256 || complete.EventDigest() != complete.EgressEventSHA256 {
		t.Fatal("acyclic audit")
	}
	entries, err := VerifyRunLedger(c.opts.RunRoot, c.opts.Authority.Policy, c.opts.Problem.RunID)
	must(t, err)
	if len(entries) != 4 || entries[3].Event != "open_prover_attempt" || entries[3].ArtifactSHA256 != complete.EventDigest() {
		t.Fatal("missing ledger")
	}
	if len(r.payloads) != 2 || !bytes.Contains(r.payloads[1], []byte("<error>")) || bytes.Contains(r.payloads[1], []byte("hostCanary")) {
		t.Fatal("feedback not sanitized")
	}
	o = leafOptions(t, c.opts.RunRoot, oneLeaf, leafHeader, 0)
	o.CallID = "testleaf2"
	o.Obligation.NodeID = "second"
	_, err = p.Prove(t.Context(), o)
	must(t, err)
	r.advance(120 * time.Second)
	must(t, p.Close())
	must(t, p.Close())
	rows, err = r.events()
	must(t, err)
	if len(rows) != 7 || len(r.gpus) != 1 || rows[6].Phase != "session_settled" || rows[6].SessionCUMilli != 100 || rows[6].SessionName != rows[0].SessionName {
		t.Fatal("session reuse", rows)
	}
	for _, row := range rows[:6] {
		if row.SessionName != rows[6].SessionName || row.SessionCUMilli != 0 {
			t.Fatal("fabricated inference CU")
		}
	}
	models, err := ColabAttributions(c.opts.RunRoot, c.opts.Authority, c.opts.Problem.RunID)
	must(t, err)
	if len(models) != 1 || models[0].Calls != 3 || models[0].VerifiedLeaves != 2 || models[0].CumulativeCUMilli != 100 || !slices.Contains(models[0].VerifiedLeafBindings, result.Receipt.Binding(complete.EventDigest())) {
		t.Fatal(models)
	}
}

func TestLeafWatchdogStopsBeforeCompletionAndAllowsProvedFallback(t *testing.T) {
	f := newPortfolioFixture(t)
	r := colabRigForRun(t, "", "run", f.root, f.auth)
	r.c.matrix.CUPolicy.PollIntervalSec = 1
	r.batches = [][]string{{"sorry", "trivial"}}
	stopped := make(chan struct{})
	r.c.invoke = func(ctx context.Context, op string, args ...string) ([]byte, error) {
		raw, err := r.invoke(ctx, op, args...)
		if op == "stop" {
			close(stopped)
		}
		return raw, err
	}
	o := leafOptions(t, f.root, oneLeaf, leafHeader, 0)
	limit, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	p := &LeafProver{controller: r.c, allow: colabTestAllowlist(), hashes: PrivateHashes{}}
	p.verify = func(ctx context.Context, _ LeafVerifyOptions) (LeafVerifyResult, error) {
		// Force the next real watchdog tick over the cap, then hold the local
		// compiler open until GPU teardown has started, not merely cancellation.
		r.mu.Lock()
		r.now = r.now.Add(180 * time.Second)
		r.balance -= 29700
		r.mu.Unlock()
		select {
		case <-stopped:
		case <-limit.Done():
			t.Fatal("GPU stop blocked behind verification")
		}
		rows, err := r.events()
		must(t, err)
		if len(rows) != 1 || rows[0].Phase != "intent" {
			t.Fatal("premature settlement", rows)
		}
		<-ctx.Done()
		return LeafVerifyResult{AttemptedCompile: true}, ctx.Err()
	}
	if _, err := p.Prove(limit, o); !errors.Is(err, ErrColabBudget) || limit.Err() != nil {
		t.Fatal("missing watchdog cause", err)
	}
	if err := p.Close(); !errors.Is(err, ErrColabBudget) {
		t.Fatal(err)
	}
	rows, err := r.events()
	must(t, err)
	if len(rows) != 3 || rows[0].Phase != "intent" || rows[1].Phase != "complete" || rows[2].Phase != "session_settled" ||
		rows[1].CallID != o.CallID || rows[1].CandidatesReturned != 16 || rows[1].CandidatesStaticallyRejected != 1 ||
		rows[1].CandidatesAttemptedCompile != 1 || rows[1].CandidatesVerified != 0 || rows[1].SessionCUMilli != 0 ||
		rows[2].SessionCUMilli != 29700 || string(readTest(t, leafPath(f.root))) != oneLeaf {
		t.Fatal("watchdog trace", rows)
	}
	entries, err := VerifyRunLedger(f.root, f.auth.Policy, "run")
	must(t, err)
	if len(entries) != 4 || entries[2].Event != "open_prover_attempt" || entries[2].ArtifactSHA256 != rows[1].EventDigest() ||
		entries[3].Event != "colab_session_settled" || entries[3].ArtifactSHA256 != rows[2].EventDigest() {
		t.Fatal("incorrect signed commitments", entries)
	}
	models, err := ColabAttributions(f.root, f.auth, "run")
	must(t, err)
	if len(models) != 1 || models[0].Calls != 1 || models[0].VerifiedLeaves != 0 || models[0].CumulativeCUMilli != 29700 {
		t.Fatal(models)
	}
	f.g.Provenance.OpenProverModels = models
	must(t, CommitGeneration(f.root, f.auth, f.g))
	sealed, err := VerifyProvenance(f.root, f.auth.Policy)
	must(t, err)
	if sealed.Status != "proved" || !reflect.DeepEqual(sealed.OpenProverModels, models) {
		t.Fatal("lost failed attempt on cloud fallback")
	}
}

func TestLeafAttemptClosesOnGenerationAndVerifierErrors(t *testing.T) {
	for _, failure := range []string{"generate", "verify"} {
		t.Run(failure, func(t *testing.T) {
			r := newColabRig(t, "", "run-failure")
			o := leafOptions(t, r.c.opts.RunRoot, oneLeaf, leafHeader, 0)
			r.batches = [][]string{{"trivial"}}
			want, returned, compiled := errColabCLI, 0, 0
			if failure == "generate" {
				r.c.invoke = func(ctx context.Context, op string, args ...string) ([]byte, error) {
					if op == "download" {
						return nil, errColabCLI
					}
					return r.invoke(ctx, op, args...)
				}
			} else {
				want, returned, compiled = ErrUnsafePath, 16, 1
			}
			p := &LeafProver{controller: r.c, allow: colabTestAllowlist(), hashes: PrivateHashes{}}
			p.verify = func(context.Context, LeafVerifyOptions) (LeafVerifyResult, error) {
				return LeafVerifyResult{AttemptedCompile: true}, ErrUnsafePath
			}
			if _, err := p.Prove(t.Context(), o); !errors.Is(err, want) {
				t.Fatal(err)
			}
			r.advance(time.Second)
			must(t, p.Close())
			rows, err := r.events()
			must(t, err)
			if len(rows) != 3 || rows[1].Phase != "complete" || rows[1].CandidatesVerified != 0 || rows[1].CandidatesReturned != returned ||
				rows[1].CandidatesAttemptedCompile != compiled || rows[1].CandidatesStaticallyRejected != 0 || rows[1].SessionCUMilli != 0 {
				t.Fatal(rows)
			}
			_, err = ColabAttributions(r.c.opts.RunRoot, r.c.opts.Authority, r.c.opts.Problem.RunID)
			must(t, err)
			must(t, r.c.Start(t.Context(), "nextcall1"))
			r.advance(time.Second)
			must(t, r.c.Close())
		})
	}
}

func TestLeafProverCheck2FailureRepairBoundAndInputRace(t *testing.T) {
	for _, changed := range []bool{false, true} {
		r := newColabRig(t, "", "run-bounded")
		c := r.c
		o := leafOptions(t, c.opts.RunRoot, oneLeaf, leafHeader, 0)
		for range 4 {
			r.batches = append(r.batches, []string{"trivial"})
		}
		p := &LeafProver{controller: c, allow: colabTestAllowlist(), hashes: PrivateHashes{}}
		p.verify = func(ctx context.Context, v LeafVerifyOptions) (LeafVerifyResult, error) {
			return verifyBranchLeaf(ctx, v, fixtureLeafGate(t, v), func(_ context.Context, _ LeafVerifyOptions, _ []byte, q leafCheck) ([]LeanDiagnostic, []string, error) {
				if q.expected == nil {
					if changed {
						writeTest(t, leafPath(c.opts.RunRoot), []byte("-- newer\n"+oneLeaf))
						return nil, nil, nil
					}
					return []LeanDiagnostic{{leafFile, 2, 8, "error", "hiddenIdentifier"}}, nil, ErrLeafRejected
				}
				return nil, nil, nil
			})
		}
		out, err := p.Prove(t.Context(), o)
		if changed {
			if !errors.Is(err, ErrUnsafePath) || string(readTest(t, leafPath(c.opts.RunRoot))) != "-- newer\n"+oneLeaf {
				t.Fatal("overwrote concurrent edit", err)
			}
		} else {
			must(t, err)
			if out.Receipt.AssembledPassed || string(readTest(t, leafPath(c.opts.RunRoot))) != oneLeaf || len(r.payloads) != 4 {
				t.Fatal("branch changed or repair cap")
			}
			for _, raw := range r.payloads {
				if bytes.Contains(raw, []byte("hiddenIdentifier")) {
					t.Fatal("diagnostic leak")
				}
			}
		}
		r.advance(time.Minute)
		must(t, p.Close())
		if changed {
			rows, err := r.events()
			must(t, err)
			if len(rows) != 3 || rows[1].Phase != "complete" || rows[1].CandidatesVerified != 0 || rows[1].CandidatesAttemptedCompile != 1 {
				t.Fatal("failed publication must not need recovery", rows)
			}
		}
		models, err := ColabAttributions(c.opts.RunRoot, c.opts.Authority, c.opts.Problem.RunID)
		must(t, err)
		if models[0].VerifiedLeaves != 0 || !changed && models[0].Calls != 4 {
			t.Fatal(models)
		}
	}
}

func TestLeafEgressRecoveryIdempotentAtEveryPublication(t *testing.T) {
	for _, boundary := range []string{"complete-zero", "complete-winner", "intent", "receipt", "after-interrupted", "settled"} {
		t.Run(boundary, func(t *testing.T) {
			f := newPortfolioFixture(t)
			i := vectorIntent(t)
			writeTest(t, leafPath(f.root), []byte(oneLeaf))
			must(t, AppendColabEgress(f.root, i))
			var receipt string
			if oneOf(boundary, "receipt", "complete-winner", "after-interrupted") {
				receipt = f.receipt(t, vectorReceipt(i))
			}
			completed := oneOf(boundary, "complete-zero", "complete-winner", "settled")
			if completed {
				complete := vectorComplete(i, receipt)
				must(t, AppendColabEgress(f.root, complete))
				if boundary == "settled" {
					f.event(t, colabCommitment(complete))
				}
			}
			settled := vectorSettlement(i)
			must(t, AppendColabEgress(f.root, settled))
			if boundary == "after-interrupted" {
				orphan := i
				orphan.Phase = "interrupted"
				orphan.OrphanReceiptSHA256 = receipt
				orphan.EgressEventSHA256 = orphan.EventDigest()
				must(t, AppendColabEgress(f.root, orphan))
			}
			for range 2 {
				must(t, ReconcileEgressRecords(f.root, f.auth, i.RunID))
			}
			d, err := openStage(f.root, false)
			must(t, err)
			defer d.Close()
			rows, err := readColabRecords(d, i.RunID)
			must(t, err)
			entries, err := VerifyRunLedger(f.root, f.auth.Policy, "run")
			must(t, err)
			if len(rows) != 3 || string(readTest(t, leafPath(f.root))) != oneLeaf {
				t.Fatal("duplicated terminal or recovered tactic", rows)
			}
			if completed {
				if len(entries) != 4 || entries[2].ArtifactSHA256 != rows[1].EventDigest() || entries[3].ArtifactSHA256 != settled.EventDigest() {
					t.Fatal(entries)
				}
			} else if rows[2].Phase != "interrupted" || rows[2].OrphanReceiptSHA256 != receipt || len(entries) != 3 || entries[2].Event != "colab_session_settled" {
				t.Fatal(rows, entries)
			}
			models, err := ColabAttributions(f.root, f.auth, "run")
			must(t, err)
			must(t, f.stop(t, "interrupted", 1, models))
		})
	}
}

func TestLeafRecoveryRejectsUnconfirmedMissingOrMismatchedEvidence(t *testing.T) {
	for _, issue := range []string{"unsettled", "orphan", "duplicate", "mismatch"} {
		f := newPortfolioFixture(t)
		i := vectorIntent(t)
		must(t, AppendColabEgress(f.root, i))
		if issue != "unsettled" {
			must(t, AppendColabEgress(f.root, vectorSettlement(i)))
		}
		switch issue {
		case "orphan":
			a := vectorReceipt(i)
			a.GoalSHA256 = digest(nil)
			f.receipt(t, a)
		case "duplicate":
			a := vectorReceipt(i)
			f.receipt(t, a)
			a.CandidateIndex++
			f.receipt(t, a)
		case "mismatch":
			e := colabCommitment(vectorSettlement(i))
			e.ControllerTabID = "ar-leaf-abcdefgh-abcd1234"
			f.event(t, e)
		}
		if ReconcileEgressRecords(f.root, f.auth, "run") == nil {
			t.Fatal("invalid recovery", issue)
		}
	}
}

func TestLeafSharedPublicationVectorAndSimplification(t *testing.T) {
	f := newPortfolioFixture(t)
	i := vectorIntent(t)
	must(t, AppendColabEgress(f.root, i))
	d, err := openStage(f.root, false)
	must(t, err)
	defer d.Close()
	h, err := publishLeafAudit(d, vectorReceipt(i))
	must(t, err)
	c := vectorComplete(i, h)
	must(t, commitColabEvent(d, f.auth, c))
	s := vectorSettlement(i)
	must(t, commitColabEvent(d, f.auth, s))
	models, err := ColabAttributions(f.root, f.auth, "run")
	must(t, err)
	entries, err := VerifyRunLedger(f.root, f.auth.Policy, "run")
	must(t, err)
	if h != "81eab8d206675e57f15f778c5ea620491ccd4494914011ebf56c542d5825b100" || c.EventDigest() != "1fdde069068c397685e2b32cc604d7f9668253b4dc5e91f92a91e6b816facd1e" || entries[2].Digest() != "24ac99415ee4d757c17ebdee481381a6ace83cf41b8db0a6cdb25d4394e02e06" || s.EventDigest() != "3717577860b64de36747eb91243b3c8b856945aa2e7134c71b0d95f44fdfa983" || entries[3].Digest() != "fba68e320748ae84e9763d51763f21e5ab8f62a47ed2692f532ddc47477d0e56" || canonicalDigest(models[0].VerifiedLeafBindings[0]) != "1b312987b3613992bfb7153795fd14e546b21ade9eb3113e14361ae1db3c6e37" {
		t.Fatal("cross-wave vector changed")
	}
	f.g.Provenance.OpenProverModels = models
	must(t, CommitGeneration(f.root, f.auth, f.g))
	baseline, err := VerifyProvenance(f.root, f.auth.Policy)
	must(t, err)
	next := testGeneration(t, 2)
	next.Provenance = baseline
	next.GuardState = f.g.GuardState
	var meta generationMeta
	must(t, novelty.Decode(f.g.RunMeta, &meta))
	meta.SimplifyOutcome = "tier1_only"
	next.RunMeta = canonical(t, meta)
	must(t, CommitGeneration(f.root, f.auth, next))
	after, err := VerifyProvenance(f.root, f.auth.Policy)
	must(t, err)
	raw, err := d.ReadFile(leafAuditDir+"/"+h+".json", toolLimit)
	must(t, err)
	if digest(raw) != h || !reflect.DeepEqual(after.OpenProverModels, models) || after.ColabEgressSHA256 != baseline.ColabEgressSHA256 || after.AuditReceiptSHA256 == baseline.AuditReceiptSHA256 {
		t.Fatal("leaf evidence not preserved")
	}
}
