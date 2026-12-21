package proof

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/tracks"
)

// Exercise the production stdlib scanner on fixture bytes in offline CI,
// where the outer Docker sandbox deliberately cannot start nested bwrap.
func fixtureScanner(t *testing.T) func(context.Context, map[string]string) ([]helperHeader, error) {
	t.Helper()
	repo, err := tracks.FindRepoRoot("")
	must(t, err)
	return func(ctx context.Context, files map[string]string) ([]helperHeader, error) {
		cmd := exec.CommandContext(ctx, "/usr/bin/python3", "-B", "-s", "-S", filepath.Join(repo, "scripts", launcherName), "--screen")
		cmd.Env = []string{"PYTHONPATH=" + filepath.Join(repo, "engine/v6"), "LANG=C.UTF-8"}
		cmd.Stdin = bytes.NewReader(canonical(t, files))
		data, err := cmd.Output()
		if err != nil {
			return nil, err
		}
		var headers []helperHeader
		err = novelty.Decode(data, &headers)
		return headers, err
	}
}
func proxyFixture(t *testing.T, role string) (*ToolProxy, string) {
	t.Helper()
	root := t.TempDir()
	must(t, InitProofLogs(root))
	writeTest(t, filepath.Join(root, "01_intake/Challenge.lean"), []byte(testChallenge))
	path := filepath.Join(root, proofDir, ".branches/b01/Solution/Main.lean")
	writeTest(t, path, []byte("import Challenge\ntheorem answer : True := by sorry\n"))
	o := ToolProxyOptions{Role: role, ChallengeSHA256: digest([]byte(testChallenge)), Budget: testBudget(t, t.TempDir()), Screen: HelperScreenOptions{RunRoot: root, BranchID: "b01", TargetDecl: "answer", TargetStatementSHA256: digest([]byte("True"))}}
	p, err := NewToolProxy(o)
	must(t, err)
	t.Cleanup(func() { must(t, p.Close()) })
	p.gate.static = fixtureScanner(t)
	p.gate.opts.Falsifier.Authority = testAuthority(t)
	p.launch = func(context.Context, ToolProxyOptions, ScreenedSolution, string) (mcpSession, error) {
		t.Fatal("unexpected Lean invocation")
		return nil, ErrInvalid
	}
	return p, path
}
func diagnostic(path string) ToolRequest {
	return ToolRequest{"lean_diagnostic_messages", map[string]any{"file_path": path}}
}
func fixtureCheck(ctx context.Context, branch string, s SubLemmaCheckSpec) (FalsifyDiagnostics, error) {
	ir, err := TranslateSubLemma(s)
	if err != nil {
		return FalsifyDiagnostics{}, err
	}
	r := SubLemmaScreenRecord{SchemaVersion: SubLemmaScreenSchema, StatementRef: s.StatementRef, BranchID: branch, SolverBackend: "finite_grid", Verdict: "survived", SandboxEnforced: true, IRSHA256: ir.SHA256(), EvaluatedFeasiblePoints: 1, TimestampUTC: time.Now().UTC().Format(time.RFC3339Nano)}
	if strings.HasSuffix(s.LeanStatement, "x < 0") {
		r.Verdict = "falsified"
		r.Witness = map[string]string{"x": "1"}
		r.WitnessReplayed = true
	}
	return fixtureDiagnostics(ctx, s, r)
}
func fixtureDiagnostics(ctx context.Context, s SubLemmaCheckSpec, r SubLemmaScreenRecord) (FalsifyDiagnostics, error) {
	d := FalsifyDiagnostics{Screen: r}
	if r.WitnessReplayed {
		ir, err := TranslateSubLemma(s)
		if err != nil {
			return d, err
		}
		d.Replay, err = fakeReplay(ctx, s, ir, r.Witness)
		if err != nil {
			return d, err
		}
		d.Screen.KernelReplaySHA256 = d.Replay.SHA256()
	}
	return d, nil
}

func TestKernelReplayCrashRecovery(t *testing.T) {
	root := t.TempDir()
	must(t, InitProofLogs(root))
	a := testAuthority(t)
	g := newHelperGate(HelperScreenOptions{RunRoot: root, BranchID: "b01", Falsifier: Falsifier{Authority: a}})
	d, err := openStage(root, false)
	must(t, err)
	defer d.Close()
	header := helperHeader{File: "Solution/Test.lean", Name: "refuted", Statement: "∀ x : ℤ, x < 0"}
	h, err := loadScreens(d, "b01")
	must(t, err)
	s := checkSpec(header.Statement)
	s.StatementRef, err = g.binding(header, h)
	must(t, err)
	result, err := fixtureCheck(t.Context(), "b01", s)
	must(t, err)
	legacy := result.Screen
	legacy.SchemaVersion = SubLemmaScreenSchemaV1
	legacy.KernelReplaySHA256 = ""
	must(t, AppendFalsify(root, legacy))
	h, err = loadScreens(d, "b01")
	must(t, err)
	s.StatementRef, err = g.binding(header, h)
	must(t, err)
	if s.NodeRevision != 2 {
		t.Fatal(s)
	}
	result, err = fixtureCheck(t.Context(), "b01", s)
	must(t, err)
	r := result.Screen
	must(t, publishReplay(d, a, *result.Replay, r))
	must(t, AppendFalsify(root, r)) // crash after (3)
	raw, err := d.ReadFile(replayPath(r), toolLimit)
	must(t, err)
	for _, bad := range []string{"unsigned", "statement", "witness"} {
		var e KernelReplayEnvelope
		must(t, novelty.Decode(raw, &e))
		switch bad {
		case "unsigned":
			e.Signature = nil
		case "statement":
			e.Receipt.NodeRevision++
		case "witness":
			e.Receipt.Witness["x"] = "2"
		}
		if bad != "unsigned" {
			must(t, e.Receipt.Validate())
			e.Signature, err = novelty.SignV3(a.TrustDir, a.Policy, novelty.V4KernelReplay, e.Receipt)
			must(t, err)
		}
		must(t, d.WriteAtomic(replayPath(r), canonical(t, e)))
		if RecoverRefutation(root, a.Policy, r) == nil {
			t.Fatal(bad)
		}
	}
	must(t, d.WriteAtomic(replayPath(r), raw))
	for range 2 {
		must(t, RecoverRefutation(root, a.Policy, r))
	}
	obs, err := readEvidence[ObstructionEvent](d, obstructionsName)
	must(t, err)
	if len(obs) != 1 || obs[0].StatementRef != r.StatementRef {
		t.Fatal(obs)
	}
}
func TestFalsifyWarningDedupAfterCrash(t *testing.T) {
	root := t.TempDir()
	must(t, InitProofLogs(root))
	d, err := openStage(root, false)
	must(t, err)
	defer d.Close()
	s := checkSpec("∀ x : ℝ, 0 ≤ x → x ≤ -1 / 1000000 → False")
	ir, err := TranslateSubLemma(s)
	must(t, err)
	r := SubLemmaScreenRecord{SchemaVersion: SubLemmaScreenSchema, StatementRef: s.StatementRef, BranchID: "b01", TimestampUTC: testTime, Verdict: "inconclusive_empty_domain", SolverBackend: "z3", IRSHA256: ir.SHA256(), SandboxEnforced: true}
	warnings, err := (solverResult{Infeasible: true}).warnings(r)
	must(t, err)
	must(t, appendWarnings(d, warnings)) // crash after (2)
	gate := newHelperGate(HelperScreenOptions{RunRoot: root, BranchID: "b01"})
	gate.check = func(context.Context, string, SubLemmaCheckSpec) (FalsifyDiagnostics, error) {
		return FalsifyDiagnostics{Screen: r, Warnings: warnings}, nil
	}
	for range 2 {
		h, err := loadScreens(d, "b01")
		must(t, err)
		_, err = gate.screenOne(t.Context(), d, h, s)
		must(t, err)
	}
	rows, err := readEvidence[FalsifyWarning](d, warningsName)
	must(t, err)
	if len(rows) != 1 || len(readTest(t, filepath.Join(root, proofDir, obstructionsName))) != 0 {
		t.Fatal(rows)
	}
}

func TestScreenSnapshotBeforeElaboration(t *testing.T) {
	p, path := proxyFixture(t, "formalizer")
	g := p.gate
	g.opts.ChallengeSHA256 = p.opts.ChallengeSHA256
	g.check = fixtureCheck
	g.opts.Planned = map[string]StatementRef{"aux1": {NodeID: "planned1", NodeRevision: 2, LeanStatementSHA256: digest([]byte("∀ (x : ℝ), x = x"))}}
	before := readTest(t, path)
	files := map[string][]byte{"Solution/Main.lean": []byte("import Challenge\ntheorem answer : True := by trivial\n"), "Solution/Math/Aux.lean": []byte("theorem aux1 (x : ℝ) : x = x := by rfl\n")}
	out, err := g.snapshot(t.Context(), files)
	must(t, err)
	if len(out.Records) != 1 || out.Records[0].StatementRef != g.opts.Planned["aux1"] {
		t.Fatal(out.Records)
	}
	files["Solution/Main.lean"][0] = 'x'
	if out.Files["Solution/Main.lean"][0] != 'i' || !bytes.Equal(before, readTest(t, path)) {
		t.Fatal("snapshot aliases branch or caller")
	}
	for _, invalid := range []map[string][]byte{
		{}, {"Solution/../Bad.lean": before}, {"Solution/Challenge.lean": before}, {"Solution/B.lean": {0xff}},
		{"Solution/A.lean": before, "Solution/Hidden.lean": []byte("axiom hidden : False")},
	} {
		if _, err := ScreenSnapshotBeforeElaboration(t.Context(), g.opts, invalid); err == nil {
			t.Fatal("accepted unsafe snapshot")
		}
	}
	_, err = g.snapshot(t.Context(), map[string][]byte{"Solution/A.lean": []byte("theorem aux1 (x : ℝ) : x < 0 := by sorry\n")})
	if !errors.Is(err, ErrHelperFalsified) {
		t.Fatal("changed planned helper bypassed falsification", err)
	}
	g.opts.ChallengeSHA256 = digest(nil)
	if _, err := g.snapshot(t.Context(), out.Files); err == nil {
		t.Fatal("unfrozen challenge")
	}
	if !bytes.Equal(before, readTest(t, path)) {
		t.Fatal("trial changed branch")
	}
}

func TestScreenStatementEditWithoutMCP(t *testing.T) {
	p, path := proxyFixture(t, "formalizer")
	gate := p.gate
	gate.check = fixtureCheck
	root := gate.opts.RunRoot
	src := `import Challenge
/-! example: /- lemma ignored : False := by sorry -/ -/
namespace Demo
private theorem helper (x : ℤ)
    (hx : x > 0) :
    x ≥ 0 := by sorry
@[simp] lemma other : ∀ (n : ℕ), n = n := by sorry
end Demo
-- theorem ignored : False := by sorry
def text := "theorem fake : False := by sorry"
theorem answer : True := by sorry
`
	writeTest(t, path, []byte(src))
	first, err := gate.screen(t.Context(), "")
	must(t, err)
	if len(first.Records) != 2 || first.Records[0].NodeID != "b01:Solution/Main.lean#Demo.helper" || first.Records[0].LeanStatementSHA256 != digest([]byte("∀ (x : ℤ), (x > 0) → x ≥ 0")) {
		t.Fatal(first.Records)
	}
	log := filepath.Join(root, proofDir, falsifyName)
	before := readTest(t, log)
	writeTest(t, path, []byte(strings.Replace(src, "by sorry", "by omega", 1)))
	_, err = gate.screen(t.Context(), "")
	must(t, err)
	if !bytes.Equal(before, readTest(t, log)) {
		t.Fatal("proof-only edit created a new statement")
	}
	// No interactive call followed this edit. Both batch consumers must stop.
	writeTest(t, path, []byte(strings.Replace(src, "x ≥ 0", "x < 0", 1)))
	for _, consumer := range []string{"APOLLO", "VerifyHelper"} {
		out, err := gate.screen(t.Context(), "")
		if !errors.Is(err, ErrHelperFalsified) || out.Files != nil || len(out.Records) != 2 || out.Records[0].NodeRevision != 2 || !out.Records[0].WitnessReplayed {
			t.Fatalf("%s could elaborate %+v: %v", consumer, out, err)
		}
	}
	d, err := openStage(root, false)
	must(t, err)
	defer d.Close()
	logRecords, err := readEvidence[SubLemmaScreenRecord](d, falsifyName)
	must(t, err)
	obs, err := readEvidence[ObstructionEvent](d, obstructionsName)
	must(t, err)
	if len(logRecords) != 3 || len(obs) != 1 || obs[0].StatementRef != logRecords[2].StatementRef || obs[0].LeanStatementSHA256 == first.Records[0].LeanStatementSHA256 {
		t.Fatal(logRecords, obs)
	}
	writeTest(t, path, []byte(src))
	reverted, err := gate.screen(t.Context(), "")
	must(t, err)
	if reverted.Records[0].NodeRevision != 3 {
		t.Fatal("stale revision reused")
	}
}

func TestHelperHeaderBoundaries(t *testing.T) {
	src := `namespace A.B
structure S where
  lemma : Nat
  theorem : Nat
def f (s : S) := s.lemma + s.theorem
theorem id_nat : ∀ n : Nat, n = n
  | 0 => rfl
  | n + 1 => rfl
end B
theorem ok : True ∧ True where
  left := trivial
  right := trivial
end A
lemma magnitude (x : ℝ) : |x| ≥ 0 := by sorry
namespace C.D
end C.D
theorem last : True := trivial
`
	headers, err := fixtureScanner(t)(t.Context(), map[string]string{"Solution/Main.lean": src})
	must(t, err)
	want := []struct{ name, statement string }{
		{"A.B.id_nat", "∀ n : Nat, n = n"}, {"A.ok", "True ∧ True"},
		{"magnitude", "∀ (x : ℝ), |x| ≥ 0"}, {"last", "True"},
	}
	if len(headers) != len(want) {
		t.Fatal(headers)
	}
	for i, h := range headers {
		if h.Name != want[i].name || h.Statement != want[i].statement {
			t.Fatal(h)
		}
	}
	if _, err = fixtureScanner(t)(t.Context(), map[string]string{"Solution/Main.lean": "lemma broken : False\ndef dummy := 1"}); err == nil {
		t.Fatal("proof delimiter borrowed from following declaration")
	}
}

func TestFalseArithmeticHeadersBlockElaboration(t *testing.T) {
	for _, tc := range []struct{ source, statement string }{
		{"theorem bad : ∀ x : ℤ, x < 0\n  | x => by sorry\ndef dummy : Nat := 1", "∀ x : ℤ, x < 0"},
		{"lemma bad : ∀ x : Int, x > 0 → x < 0 | x, _ => aux x\nwhere\n  aux (y : Int) : y < 0 := by sorry", "∀ x : Int, x > 0 → x < 0"},
		{"lemma bad (x : ℝ) (hx : x > 0) (y : ℝ) (hy : y > 0) : x + y < 0 := by sorry", "∀ (x : ℝ) (y : ℝ), (x > 0) → (y > 0) → x + y < 0"},
		{"lemma bad (x : ℝ) (hx : (x + 1) > 0) : x < -2 := by sorry", "∀ (x : ℝ), ((x + 1) > 0) → x < -2"},
		{"lemma bad {x : ℤ} -- parameter\n (hx : x > 0) : /- claim -/ x < 0 := by sorry", "∀ (x : ℤ), (x > 0) → x < 0"},
	} {
		p, path := proxyFixture(t, "formalizer")
		writeTest(t, path, []byte(tc.source))
		p.gate.check = func(ctx context.Context, branch string, s SubLemmaCheckSpec) (FalsifyDiagnostics, error) {
			if s.LeanStatement != tc.statement {
				t.Fatalf("got %q, want %q", s.LeanStatement, tc.statement)
			}
			if lean := os.Getenv("AR_V6_TEST_LEAN_ROOT"); lean != "" {
				f := Falsifier{Runtime: ToolRuntime{RuntimeRoot: filepath.Dir(filepath.Dir(lean))}}
				return f.CheckDiagnostics(ctx, branch, s)
			}
			d, err := fixtureCheck(ctx, branch, s)
			r := d.Screen
			if err == nil {
				r.Verdict, r.WitnessReplayed = "falsified", true
				r.Witness = map[string]string{"x": "1"}
				if strings.Contains(tc.statement, "(y : ℝ)") {
					r.Witness["y"] = "1"
				}
			}
			if err != nil {
				return d, err
			}
			return fixtureDiagnostics(ctx, s, r)
		}
		if _, err := p.Dispatch(t.Context(), diagnostic("Solution/Main.lean")); !errors.Is(err, ErrHelperFalsified) {
			t.Fatalf("%s: %v", tc.source, err)
		}
	}
}

func TestPlannedAndImportedHelpersBeforeDiagnostics(t *testing.T) {
	p, path := proxyFixture(t, "formalizer")
	imported := filepath.Join(filepath.Dir(path), "Vault/Fact.lean")
	writeTest(t, path, []byte("import Solution.Vault.Fact\ntheorem answer : True := by sorry\n"))
	writeTest(t, imported, helperSource("lemma fact : ∀ x : ℤ, x > 0 → x ≥ 0 := by sorry"))
	prior := checkSpec("∀ x : ℤ, x > 0 → x ≥ 0")
	prior.NodeID = "planned"
	prior.NodeRevision = 3
	r, err := fixtureCheck(t.Context(), "b01", prior)
	must(t, err)
	must(t, AppendFalsify(p.opts.Screen.RunRoot, r.Screen))
	p.gate.opts.Planned = map[string]StatementRef{"Solution.Vault.base.fact": prior.StatementRef}
	p.gate.check = func(context.Context, string, SubLemmaCheckSpec) (FalsifyDiagnostics, error) {
		t.Fatal("exact prior check ignored")
		return r, nil
	}
	ok, err := p.gate.screen(t.Context(), "Solution/Main.lean")
	must(t, err)
	if len(ok.Records) != 1 || ok.Records[0].StatementRef != prior.StatementRef {
		t.Fatal(ok.Records)
	}
	p.gate.check = fixtureCheck
	writeTest(t, imported, helperSource("lemma fact : ∀ x : ℤ, x > 0 → x < 0 := by sorry"))
	if _, err = p.Dispatch(t.Context(), diagnostic("Solution/Main.lean")); !errors.Is(err, ErrHelperFalsified) {
		t.Fatal(err)
	}
	var rec SubLemmaScreenRecord
	lines := bytes.Split(bytes.TrimSpace(readTest(t, filepath.Join(p.opts.Screen.RunRoot, proofDir, falsifyName))), []byte("\n"))
	must(t, Decode(lines[1], &rec))
	if rec.NodeID != "planned" || rec.NodeRevision != 4 || rec.Verdict != "falsified" {
		t.Fatal(rec)
	}
}

func TestProxyStaticAndIdentityOnEveryFile(t *testing.T) {
	p, path := proxyFixture(t, "formalizer")
	req := diagnostic("Solution/Main.lean")
	for _, src := range []string{"#eval 1", "axiom bad : False", "run_cmd pure ()", "unsafe def f := 0", "elab \"x\" : tactic => pure ()", "theorem broken : False", "axiom/- sep -/bad : False"} {
		writeTest(t, path, []byte(src))
		if _, err := p.Dispatch(t.Context(), req); err == nil {
			t.Fatal("allowed", src)
		}
	}
	writeTest(t, path, []byte("import Solution.Fact\n"))
	fact := filepath.Join(filepath.Dir(path), "Fact.lean")
	writeTest(t, fact, []byte("#eval 1"))
	if _, err := p.Dispatch(t.Context(), req); err == nil {
		t.Fatal("unscanned import")
	}
	must(t, os.Remove(fact))
	must(t, os.Symlink(path, fact))
	if _, err := p.Dispatch(t.Context(), req); err == nil {
		t.Fatal("symlink")
	}
	must(t, os.Remove(fact))
	must(t, os.Link(path, fact))
	if _, err := p.Dispatch(t.Context(), req); err == nil {
		t.Fatal("hardlink")
	}
	must(t, os.Remove(fact))
	writeTest(t, fact, []byte("-- safe"))
	p.gate.static = func(context.Context, map[string]string) ([]helperHeader, error) {
		must(t, os.Rename(fact, fact+".old"))
		writeTest(t, fact, []byte("-- safe"))
		must(t, os.Remove(fact+".old"))
		return nil, nil
	}
	if _, err := p.Dispatch(t.Context(), req); !errors.Is(err, ErrUnsafePath) {
		t.Fatal("identical replacement", err)
	}
}

func TestSimplificationScreenKeepsBaselineLogsImmutable(t *testing.T) {
	p, _ := proxyFixture(t, "simplify-finder")
	g := p.gate
	g.opts.SolutionPath = "Solution"
	g.check = fixtureCheck
	stage := filepath.Join(g.opts.RunRoot, proofDir)
	writeTest(t, filepath.Join(stage, "Solution/Main.lean"), []byte("lemma fact : True := trivial\n"))
	_, err := g.screen(t.Context(), "Solution/Main.lean")
	must(t, err)
	if len(readTest(t, filepath.Join(stage, falsifyName))) != 0 || len(readTest(t, filepath.Join(stage, ".simplify_work", falsifyName))) == 0 {
		t.Fatal("post-proof trial changed signed evidence")
	}
}

func TestTargetNameCannotHideModifiedHelper(t *testing.T) {
	p, path := proxyFixture(t, "formalizer")
	p.gate.check = fixtureCheck
	writeTest(t, path, []byte("theorem answer : ∀ x : ℤ, x > 0 → x < 0 := by sorry\n"))
	if _, err := p.Dispatch(t.Context(), diagnostic("Solution/Main.lean")); !errors.Is(err, ErrHelperFalsified) {
		t.Fatal("target exemption by name alone", err)
	}
}

func TestProxyRejectsReplacedBranchAndReapsBeforeSwitch(t *testing.T) {
	p, path := proxyFixture(t, "formalizer")
	writeTest(t, filepath.Join(filepath.Dir(path), "Other.lean"), []byte("import Challenge\n"))
	one, two := &fixtureMCP{}, &fixtureMCP{}
	p.launch = one.launch
	_, err := p.Dispatch(t.Context(), diagnostic("Solution/Main.lean"))
	must(t, err)
	p.launch = func(context.Context, ToolProxyOptions, ScreenedSolution, string) (mcpSession, error) {
		if one.closed.Load() != 1 {
			t.Fatal("started a second session before reaping the first")
		}
		return two, nil
	}
	_, err = p.Dispatch(t.Context(), diagnostic("Solution/Other.lean"))
	must(t, err)
	if two.calls.Load() != 1 {
		t.Fatal("file switch did not rotate the namespace")
	}
	dir := filepath.Dir(path)
	must(t, os.Rename(dir, dir+".previous"))
	writeTest(t, path, []byte("import Challenge\n"))
	if _, err = p.Dispatch(t.Context(), diagnostic("Solution/Main.lean")); !errors.Is(err, ErrUnsafePath) {
		t.Fatal("replacement accepted", err)
	}
}

func TestCompletionsResolveDetails(t *testing.T) {
	for _, v := range []any{0, float64(0), 1, -1, 257, 0.5, "0"} {
		_, _, err := leanArguments(ToolRequest{"lean_completions", map[string]any{"file_path": "Solution/Main.lean", "line": 1, "column": 1, "resolve_details": v}})
		if (err == nil) != (v == 0 || v == float64(0) || v == 1) {
			t.Fatalf("resolve_details=%#v: %v", v, err)
		}
	}
}

func TestClosedMCPAllowlist(t *testing.T) {
	for _, role := range []string{"formalizer", "simplify-finder", "simplify-editor"} {
		p, _ := proxyFixture(t, role)
		for _, tool := range []string{"lean_goal", "lean_term_goal", "lean_diagnostic_messages", "lean_hover_info", "lean_completions", "lean_file_outline"} {
			want := role != "simplify-finder" || tool != "lean_completions"
			if LeanToolAllowed(role, tool) != want || LeanToolAllowed("strategist", tool) {
				t.Fatal(role, tool)
			}
		}
		denied := []string{"lean_multi_attempt", "lean_declaration_file", "lean_run_code", "lean_build", "lean_profile_proof", "lean_redundant_hypotheses", "lean_minimal_hypotheses", "lean_verify", "lean_leansearch", "lean_leanfinder", "lean_loogle", "lean_local_search", "lean_hammer_premise", "lean_code_actions", "lean_get_widgets", "lean_unknown", "tools/call", ""}
		if role == "simplify-finder" {
			denied = append(denied, "lean_completions")
		}
		for _, tool := range denied {
			if _, err := p.Dispatch(t.Context(), ToolRequest{Tool: tool}); !errors.Is(err, ErrToolNotAllowed) {
				t.Fatal(tool, err)
			}
		}
		for _, path := range []string{"/workspace/Solution/Main.lean", "Solution/../Challenge.lean", "Solution/.scratch.lean", "file:///x.lean", "Solution/Missing.lean"} {
			if _, err := p.Dispatch(t.Context(), diagnostic(path)); err == nil {
				t.Fatal(path)
			}
		}
		req := diagnostic("Solution/Main.lean")
		req.Arguments["code"] = "#eval 1"
		if _, err := p.Dispatch(t.Context(), req); !errors.Is(err, ErrToolNotAllowed) {
			t.Fatal("spliced code", err)
		}
	}
}

type fixtureMCP struct {
	active, calls, closed atomic.Int32
	counts                []int
	before                func()
}

func (f *fixtureMCP) count() (int, error) {
	if len(f.counts) == 0 {
		return 2, nil
	}
	x := f.counts[0]
	f.counts = f.counts[1:]
	return x, nil
}
func (f *fixtureMCP) call(_ context.Context, _ string, args map[string]any) (json.RawMessage, error) {
	if f.active.Add(1) != 1 || (args["file_path"] != "/workspace/Solution/Main.lean" && args["file_path"] != "/workspace/Solution/Other.lean") {
		return nil, ErrInvalid
	}
	defer f.active.Add(-1)
	if f.before != nil {
		f.before()
	}
	f.calls.Add(1)
	time.Sleep(5 * time.Millisecond)
	return json.RawMessage(`{"ok":true}`), nil
}
func (f *fixtureMCP) close() error { f.closed.Add(1); return nil }
func (f *fixtureMCP) launch(context.Context, ToolProxyOptions, ScreenedSolution, string) (mcpSession, error) {
	return f, nil
}
func TestKernelReplayStopsLSPBeforeScreen(t *testing.T) {
	p, path := proxyFixture(t, "formalizer")
	m := &fixtureMCP{}
	p.launch = m.launch
	_, err := p.Dispatch(t.Context(), diagnostic("Solution/Main.lean"))
	must(t, err)
	writeTest(t, path, []byte("theorem newhelper : ∀ x : ℤ, x < 0 := by sorry\n"))
	p.gate.check = func(ctx context.Context, branch string, s SubLemmaCheckSpec) (FalsifyDiagnostics, error) {
		if p.session != nil || m.closed.Load() != 1 {
			t.Fatal("live Lean session during screening")
		}
		return fixtureCheck(ctx, branch, s)
	}
	_, err = p.Dispatch(t.Context(), diagnostic("Solution/Main.lean"))
	if !errors.Is(err, ErrHelperFalsified) || m.closed.Load() != 1 {
		t.Fatal(err)
	}
}

func TestSerializedSessionAndProcGuard(t *testing.T) {
	p, path := proxyFixture(t, "formalizer")
	writeTest(t, path, []byte("lemma helper : True := by trivial\n"))
	p.gate.check = fixtureCheck
	static := p.gate.static
	var screens atomic.Int32
	p.gate.static = func(ctx context.Context, files map[string]string) ([]helperHeader, error) {
		screens.Add(1)
		return static(ctx, files)
	}
	m := &fixtureMCP{before: func() {
		var r SubLemmaScreenRecord
		raw := readTest(t, filepath.Join(p.opts.Screen.RunRoot, proofDir, falsifyName))
		must(t, Decode(raw, &r))
		when, err := time.Parse(time.RFC3339Nano, r.TimestampUTC)
		must(t, err)
		if !when.Before(time.Now()) {
			t.Error("post-elaboration record")
		}
	}}
	p.launch = m.launch
	var wg sync.WaitGroup
	for range 5 {
		wg.Go(func() {
			if _, err := p.Dispatch(t.Context(), diagnostic("Solution/Main.lean")); err != nil {
				t.Error(err)
			}
		})
	}
	wg.Wait()
	if screens.Load() != 5 || m.calls.Load() != 5 || p.PeakLeanProcesses() != 2 {
		t.Fatal("missed screen or dispatch")
	}
	writeTest(t, path, []byte("#eval 1"))
	if _, err := p.Dispatch(t.Context(), diagnostic("Solution/Main.lean")); err == nil || m.calls.Load() != 5 {
		t.Fatal("unsafe second call")
	}
	must(t, p.Close())
	if m.closed.Load() != 1 {
		t.Fatal("session leaked")
	}
	for _, counts := range [][]int{{3}, {1, 3}} {
		q, _ := proxyFixture(t, "simplify-editor")
		bad := &fixtureMCP{counts: counts}
		q.launch = bad.launch
		if _, err := q.Dispatch(t.Context(), diagnostic("Solution/Main.lean")); !errors.Is(err, ErrLeanProcessLimit) || bad.closed.Load() != 1 || bad.calls.Load() != int32(len(counts)-1) {
			t.Fatal("guard failed", counts, err)
		}
	}
}
func TestUnixSocketAndLocalLoogle(t *testing.T) {
	p, _ := proxyFixture(t, "simplify-finder")
	trust, lean, _ := indexFixture(t)
	_, err := BuildLocalLoogle(t.Context(), trust, lean)
	must(t, err)
	runtime := filepath.Dir(filepath.Dir(lean))
	writeTest(t, filepath.Join(runtime, "research/v6/do_not_duplicate_2026_12.json"), []byte("{}"))
	p.opts.TrustDir = trust
	p.opts.Screen.Falsifier.Runtime.RuntimeRoot = runtime
	out, err := p.Dispatch(t.Context(), ToolRequest{"loogle-local", map[string]any{"pattern": mapPattern, "limit": 1}})
	must(t, err)
	if !bytes.Contains(out, []byte("List.map")) {
		t.Fatal(string(out))
	}
	dir := t.TempDir()
	must(t, os.Chmod(dir, 0700))
	s, err := p.Listen(dir)
	must(t, err)
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	done := make(chan error, 1)
	go func() { done <- s.Serve(ctx) }()
	for _, tc := range []struct{ body, want string }{
		{`{"tool":"lean_multi_attempt","arguments":{}}`, "tool_not_allowed"},
		{`{"tool":"lean_goal","arguments":{},"role":"formalizer"}`, "invalid_tool_request"},
		{`{"tool":"loogle-local","arguments":{"pattern":"(?a → ?b) → List ?a → List ?b"}}`, "List.map"},
	} {
		conn, err := net.Dial("unix", s.Path())
		must(t, err)
		must(t, conn.SetDeadline(time.Now().Add(3*time.Second)))
		_, err = conn.Write([]byte(tc.body + "\n"))
		must(t, err)
		var raw json.RawMessage
		must(t, json.NewDecoder(conn).Decode(&raw))
		conn.Close()
		if !bytes.Contains(raw, []byte(tc.want)) {
			t.Fatal(string(raw))
		}
	}
	cancel()
	if !errors.Is(<-done, context.Canceled) {
		t.Fatal("serve cancellation")
	}
	must(t, s.Close())
	if _, err = os.Lstat(s.Path()); !os.IsNotExist(err) {
		t.Fatal("socket not retired")
	}
}

func TestMathlibSemanticClosedArguments(t *testing.T) {
	p, _ := proxyFixture(t, "simplify-finder")
	bad := []map[string]any{
		{},
		{"query": ""},
		{"query": "   "},
		{"query": strings.Repeat("a", 1025)},
		{"query": "vector norm", "limit": 0},
		{"query": "vector norm", "limit": 51},
		{"query": "vector norm", "limit": 1.5},
		{"query": "vector norm", "hybrid": "yes"},
		{"query": "vector norm", "pattern": mapPattern},
		{"query": 3},
	}
	for _, args := range bad {
		if _, err := p.Dispatch(t.Context(), ToolRequest{"mathlib-semantic", args}); !errors.Is(err, ErrInvalid) {
			t.Fatalf("args %+v: want ErrInvalid, got %v", args, err)
		}
	}
	if _, err := p.Dispatch(t.Context(), ToolRequest{"mathlib-semantic", map[string]any{"query": "vector norm", "limit": 10, "hybrid": true}}); err == nil || errors.Is(err, ErrToolNotAllowed) {
		t.Fatalf("valid closed args not dispatched: %v", err)
	}
	for _, role := range []string{"formalizer", "simplify-editor", "simplify-finder"} {
		q, _ := proxyFixture(t, role)
		if _, err := q.Dispatch(t.Context(), ToolRequest{"mathlib-semantic", map[string]any{"query": "", "extra": true}}); !errors.Is(err, ErrInvalid) {
			t.Fatalf("role %s args: %v", role, err)
		}
	}
}
