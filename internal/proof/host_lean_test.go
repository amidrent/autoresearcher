//go:build host_lean

package proof

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/v6/verifier"
	"autoresearcher/internal/version"
)

func hostLean(t *testing.T) string {
	t.Helper()
	root, err := verifier.FindLeanRoot(os.Getenv("AR_V6_TEST_LEAN_ROOT"))
	must(t, err)
	return root
}

func hostFalsifier(t *testing.T) Falsifier {
	return Falsifier{Runtime: ToolRuntime{RuntimeRoot: filepath.Dir(filepath.Dir(hostLean(t)))}}
}

// Let the package's serial probes (including the slot-2 cancellation test)
// finish first. Keep the real-tool cases in one sequential lane: the process
// census must never see a sibling case's Lean jobs in this test binary.
func TestHostV4ProofTools(t *testing.T) {
	t.Parallel()
	t.Run("falsifier", hostSolverChecks)
	t.Run("apollo", hostApollo)
	t.Run("vendored-helper", hostVendoredHelper)
	t.Run("mcp-switch-with-batch", hostSwitchWithBatch)
	t.Run("independent-controllers", hostIndependentBudgets)
	t.Run("polish-crash", hostPolishRecovery)
	t.Run("zero-drift", hostZeroDriftRollback)
}

func TestHostPiVecEuclidVecParity(t *testing.T) {
	f := hostFalsifier(t)
	f.Budget = hostBudget(t)
	lease, err := f.Budget.AcquireBatch(t.Context())
	must(t, err)
	defer lease.Close()
	lr, err := loadLeanRuntime(f.Runtime)
	must(t, err)
	defer lr.close()
	project, err := PinDir(t.TempDir())
	must(t, err)
	defer project.Close()
	// Same vector: the Pi sup norm is at most one; its L2 norm is not.
	for _, tc := range []struct{ typ, goal, w string }{{"Fin 2 → ℝ", "‖x‖ ≤ 1 → False", `["1","1"]`}, {"EuclideanSpace ℝ (Fin 2)", "‖x‖ ≤ 1", `["1","1"]`}} {
		s := checkSpec("∀ x : " + tc.typ + ", " + tc.goal)
		ir, err := TranslateSubLemma(s)
		must(t, err)
		o := replaySources(s, ir, map[string]string{"x": tc.w})
		var binds domainBinds
		defer binds.close()
		args, err := (&lakeStage{project: project}).args(lr, &binds)
		must(t, err)
		args = append(args, "--", "/usr/bin/prlimit", "--cpu=30:30", "--as=34359738368:34359738368", "--", "/opt/lean/bin/lean", "--stdin")
		ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
		out, err := runDomain(ctx, &binds, args, o.Source)
		cancel()
		if err != nil {
			t.Fatalf("%s: %s %v", tc.typ, out, err)
		}
	}
}
func TestHostNumericWarning(t *testing.T) {
	f := hostFalsifier(t)
	for _, tc := range []struct{ statement, kind, warning string }{
		{"∀ x : ℝ, 0 ≤ x → x ≤ -1 / 1000000 → False", "smt2_structured", "exact_unsat"},
		{"∀ u : Fin 2 → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ 1) → ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ y + u 0 ≤ 1 / 2 ∧ y - u 0 ≥ 1 / 2", "auto", "numerical_violation"},
		{"∀ u : ℝ, ∃ y : ℝ, y = u", "numeric", ""},
	} {
		s := checkSpec(tc.statement)
		s.Kind = tc.kind
		d, err := f.CheckDiagnostics(t.Context(), "b01", s)
		must(t, err)
		if d.Screen.WitnessReplayed || tc.warning == "" && (len(d.Warnings) > 0 || d.Screen.Verdict != "inconclusive_unknown") || tc.warning != "" && (len(d.Warnings) != 1 || d.Warnings[0].EvidenceKind != tc.warning) {
			t.Fatal(d)
		}
	}
}

func TestHostInterleavedRefutation(t *testing.T) {
	f := hostFalsifier(t)
	f.Budget = hostBudget(t)
	s := checkSpec("∀ (x : ℕ) (hx : x = 0) (y : ℕ), y = 0")
	s.Kind = "smt2_structured"
	d, err := f.CheckDiagnostics(t.Context(), "b01", s)
	must(t, err)
	if d.Screen.Verdict != "falsified" || !d.Screen.WitnessReplayed || d.Replay == nil || d.Replay.Validate() != nil || d.Screen.KernelReplaySHA256 != d.Replay.SHA256() || len(d.Warnings) != 0 {
		t.Fatalf("expected kernel-verified HARD_PRUNE: %+v", d)
	}
	t.Logf("interleaved HARD_PRUNE: %v (%d ms)", d.Screen.Witness, d.Screen.ElapsedMS)
}

func TestHostPlausibleRefutation(t *testing.T) {
	f := hostFalsifier(t)
	f.Budget = hostBudget(t)
	s := checkSpec("∀ n : ℕ, n > 2 → n * n < 2 * n + 3")
	d, err := f.CheckDiagnostics(t.Context(), "b01", s)
	must(t, err)
	if d.Screen.Verdict != "falsified" || d.Screen.SolverBackend != "plausible" || d.Replay == nil || d.Replay.Validate() != nil {
		t.Fatalf("%+v", d)
	}
	t.Logf("Plausible + kernel %d ms", d.Screen.ElapsedMS)
}

func hostSolverChecks(t *testing.T) {
	f := hostFalsifier(t)
	for _, tc := range []struct{ kind, backend string }{{"smt2_structured", "z3"}, {"sympy", "sympy"}} {
		t.Run(tc.backend, func(t *testing.T) {
			s := checkSpec("∀ (x : ℝ), x = 1 / 2 → x ≥ 1")
			s.Kind = tc.kind
			ir, err := TranslateSubLemma(s)
			must(t, err)
			got, err := f.Check(t.Context(), "b01", s)
			must(t, err)
			if got.StatementRef != s.StatementRef || got.IRSHA256 != ir.SHA256() || got.SolverBackend != tc.backend || !got.SandboxEnforced ||
				got.Verdict != "falsified" || !got.WitnessReplayed || got.Witness["x"] != "1/2" {
				t.Fatalf("missing exact replay: %+v", got)
			}
		})
	}
	t.Run("wall-kill", func(t *testing.T) {
		// Exhaust the outer wall clock before the Python per-point deadline.
		// Every point is feasible; no early witness or solver heuristic can win.
		axis := make([]string, 256)
		for i := range axis {
			axis[i] = strconv.Itoa(i + 1)
		}
		s := checkSpec("∀ (x y : ℤ), " + strings.Repeat("x * y + ", 96) + "x ≥ 0")
		s.Kind = "finite_grid"
		s.Variables = []SolverVariable{{"x", "Int", axis}, {"y", "Int", axis}}
		if maxSolverTime != 30*time.Second {
			t.Fatal("unexpected solver cap", maxSolverTime)
		}
		// Observe the real bwrap deadline receipt before Check maps it to
		// inconclusive_timeout. A cooperative solver response is not a kill.
		got, err := f.check(t.Context(), "b01", s, func(ctx context.Context, in []byte) ([]byte, error) {
			out, err := f.invoke(ctx, in)
			var exit *domainExit
			if !errors.As(err, &exit) || !errors.Is(err, context.DeadlineExceeded) || len(out) != 0 {
				t.Fatalf("expected killed namespace, got %s: %v", out, err)
			}
			return out, err
		})
		must(t, err)
		if got.Verdict != "inconclusive_timeout" || !got.SandboxEnforced || got.WitnessReplayed || got.ElapsedMS < 4900 || got.ElapsedMS > 7500 {
			t.Fatal("wrong hard cap receipt", got)
		}
		t.Logf("Domain B wall timeout: %dms", got.ElapsedMS)
	})
}

func hostBudget(t *testing.T) *Budget {
	t.Helper()
	b, err := NewBudget()
	must(t, err)
	t.Cleanup(func() { must(t, b.Close()) })
	uid := strconv.Itoa(os.Geteuid())
	home, err := ownerHomeDir(uid)
	must(t, err)
	if b.dir.path != filepath.Join(home, ".local/state/autoresearcher/lean-budget-"+uid) {
		t.Fatal("budget is not rooted at the passwd home")
	}
	return b
}

func hostBranch(t *testing.T, challenge string) (HelperScreenOptions, string) {
	t.Helper()
	root := t.TempDir()
	must(t, InitProofLogs(root))
	writeTest(t, filepath.Join(root, "01_intake/Challenge.lean"), []byte(challenge))
	screen := HelperScreenOptions{RunRoot: root, BranchID: "b01", Falsifier: hostFalsifier(t)}
	return screen, filepath.Join(root, proofDir, ".branches/b01/Solution")
}

func hostApollo(t *testing.T) {
	const challenge = "import Mathlib.Data.Real.Basic\n"
	screen, dir := hostBranch(t, challenge)
	writeTest(t, filepath.Join(dir, "Support.lean"), []byte("import Challenge\n"))
	o := BranchRepairOptions{Screen: screen, Budget: hostBudget(t), ChallengeSHA256: digest([]byte(challenge)), Target: "Solution/Main.lean"}
	const goals = `import Solution.Support
/-! The branch uses a precompiled local dependency. -/
example (x : ℝ) : 0 ≤ x^2 := by sorry
example (α β : Type) (f : α → β) (a b : α) (h : a = b) : f a = f b := by sorry
`
	for remaining, extra := range []string{"", "example : False := by sorry\n"} {
		path, source := filepath.Join(dir, "Main.lean"), []byte(goals+extra)
		writeTest(t, path, source)
		got, err := RepairBranchFile(t.Context(), o)
		must(t, err)
		if !got.SandboxEnforced || got.CompiledOK != (remaining == 0) || got.PartialProgress != (remaining == 1) ||
			got.SorryBefore != 2+remaining || got.SorryAfter != remaining || got.InputSHA256 != digest(source) ||
			!maps.Equal(got.Replacements, map[string]string{"0": "positivity", "1": "grind"}) ||
			!bytes.Contains(got.Source, []byte("import Mathlib.Tactic.Positivity\n/-!")) || !bytes.HasSuffix(got.Source, []byte(extra)) ||
			!bytes.Equal(readTest(t, path), source) {
			t.Fatalf("wrong branch repair: %v, %s", got.Replacements, got.Source)
		}
	}
}

func hostTarget(t *testing.T, root string) verifier.Options {
	t.Helper()
	path := filepath.Join(root, "01_intake/Challenge.lean")
	writeTest(t, path, []byte("def target : Prop := 1 = 1\n"))
	r := testkeys.Lean(t, path, "target", "control")
	return verifier.Options{ChallengePath: path, TargetDecl: r.TargetDecl, ProblemID: r.ProblemID,
		Track: r.Track, Clearance: r.Config, LeanRoot: hostLean(t)}
}

func hostBatch(ctx context.Context, b *Budget, o verifier.Options) (verifier.Receipt, error) {
	p, err := b.AcquireBatch(ctx)
	if err != nil {
		return verifier.Receipt{}, err
	}
	defer p.Close()
	a, err := verifier.Verify(ctx, o)
	if err != nil || a.Status != "verified" || !a.ComparatorPass || !a.LeancheckerPass || !a.SandboxEnforced || a.SandboxBackend != "bwrap-unshare-net" || a.SorryCount != 0 {
		return a, fmt.Errorf("batch verifier: %v: %+v", err, a)
	}
	return a, nil
}

func hostVendoredHelper(t *testing.T) {
	root, budget := t.TempDir(), hostBudget(t)
	must(t, InitVault(root))
	c := VaultCandidate{BranchID: "b01", Slug: "base", Decl: "Solution.Vault.base.fact", Options: hostTarget(t, root),
		ExpectedType: []byte("import Challenge\ndef V6Expected : Prop := 1 = 1\n")}
	for _, tc := range []struct{ body, code string }{
		{"theorem fact : True := trivial", "STATEMENT_DRIFT"},
		{"theorem viaNative : 1 = 1 := by decide +native\ntheorem fact : 1 = 1 := viaNative", "UNAPPROVED_AXIOM"},
		{"theorem fact : 1 = 1 := rfl", ""},
	} {
		src := helperSource(tc.body)
		writeTest(t, branchFile(root, c.BranchID, c.Slug), src)
		e, credit, err := HarvestVault(t.Context(), root, budget, c)
		if tc.code != "" {
			if err == nil || !strings.Contains(err.Error(), tc.code) || credit {
				t.Fatalf("helper audit: want %s, got %v", tc.code, err)
			}
			continue
		}
		must(t, err)
		idx, err := VerifyVault(root, digest(readTest(t, c.Options.ChallengePath)))
		must(t, err)
		if !credit || !slices.Equal(idx.Entries, []VaultEntry{e}) || e.ExpectedTypeSHA256 != digest(c.ExpectedType) || e.SourceSHA256 != digest(src) {
			t.Fatal("wrong audited helper inventory", idx)
		}
	}
	must(t, VendorVaultIntoBranch(root, "b02"))
	c.Options.SolutionPath = filepath.Dir(filepath.Dir(branchFile(root, "b02", c.Slug)))
	writeTest(t, filepath.Join(c.Options.SolutionPath, "Main.lean"), []byte("import Solution.Vault.base\ntheorem Solution.target : 1 = 1 := Solution.Vault.base.fact\n"))
	rec, err := hostBatch(t.Context(), budget, c.Options)
	must(t, err)
	if len(rec.SolutionFiles) != 2 || rec.ResolvedProofDecl != "Solution.target" {
		t.Fatal("vendored theorem not part of final kernel inventory", rec)
	}
}

// A task can disappear between listing it and opening its children file.
func procGone(err error) bool {
	return os.IsNotExist(err) || errors.Is(err, syscall.ESRCH)
}

// Inspect the test controllers' actual descendants, not their lease counts or
// process groups. Every thread may fork; Lean file workers can call setsid.
func leanTree(root int) ([]int, error) {
	pending := []int{root}
	seen := map[int]bool{}
	var lean []int
	for len(pending) > 0 {
		pid := pending[0]
		pending = pending[1:]
		if seen[pid] {
			continue
		}
		seen[pid] = true
		base := "/proc/" + strconv.Itoa(pid)
		comm, err := os.ReadFile(base + "/comm")
		if procGone(err) {
			continue
		}
		if err != nil {
			return nil, err
		}
		exe, _ := os.Readlink(base + "/exe")
		if oneOf(filepath.Base(exe), "lean", "leanchecker") || oneOf(strings.TrimSpace(string(comm)), "lean", "leanchecker") {
			lean = append(lean, pid)
		}
		tasks, err := os.ReadDir(base + "/task")
		if err != nil && !procGone(err) {
			return nil, err
		}
		for _, task := range tasks {
			data, err := os.ReadFile(base + "/task/" + task.Name() + "/children")
			if err != nil && !procGone(err) {
				return nil, err
			}
			for _, child := range strings.Fields(string(data)) {
				id, err := strconv.Atoi(child)
				if err != nil {
					return nil, err
				}
				pending = append(pending, id)
			}
		}
	}
	return lean, nil
}

func observeLean(t *testing.T, roots ...int) <-chan struct{} {
	t.Helper()
	stop, done, full := make(chan struct{}), make(chan struct{}), make(chan struct{})
	peak := 0
	go func() {
		defer close(done)
		tick := time.NewTicker(15 * time.Millisecond)
		defer tick.Stop()
		for {
			select {
			case <-stop:
				return
			case <-tick.C:
			}
			var pids []int
			for i, root := range roots {
				group, err := leanTree(root)
				if err != nil {
					t.Error("/proc inspection", err)
					return
				}
				// Do not combine a just-reaped process with its replacement.
				group = slices.DeleteFunc(group, func(pid int) bool {
					_, err := os.Stat(fmt.Sprintf("/proc/%d", pid))
					return procGone(err)
				})
				if len(roots) == 2 && (i == 0 && len(group) > 2 || i == 1 && len(group) > 1) {
					t.Errorf("MCP/batch partition exceeded by controller %d: %v", i, group)
					return
				}
				pids = append(pids, group...)
			}
			if len(pids) > 3 {
				t.Errorf("Lean process cap exceeded: %v", pids)
				return
			}
			if len(pids) > peak {
				peak = len(pids)
				if peak == 3 {
					close(full)
				}
			}
		}
	}()
	t.Cleanup(func() {
		close(stop)
		<-done
		t.Logf("/proc controllers=%d peak Lean processes=%d", len(roots), peak)
		if peak != 3 {
			t.Error("missing simultaneous MCP pair and batch process")
		}
	})
	return full
}

func hostMCP(t *testing.T, b *Budget, trust string) (*ToolProxy, string) {
	t.Helper()
	screen, dir := hostBranch(t, testChallenge)
	for _, name := range []string{"a", "b"} {
		src := fmt.Sprintf("import Challenge\ntheorem check_%s (%s : Nat) : %s = %s := by\n  sorry\n", name, name, name, name)
		writeTest(t, filepath.Join(dir, name+".lean"), []byte(src))
	}
	p, err := NewToolProxy(ToolProxyOptions{Screen: screen, Role: "formalizer", Budget: b, TrustDir: trust, ChallengeSHA256: digest([]byte(testChallenge))})
	must(t, err)
	t.Cleanup(func() { must(t, p.Close()) })
	return p, dir
}

func hostGoal(t *testing.T, ctx context.Context, p *ToolProxy, name string) {
	t.Helper()
	args := map[string]any{"file_path": "Solution/" + name + ".lean", "line": 3, "column": 3, "format": "text"}
	raw, err := p.Dispatch(ctx, ToolRequest{Tool: "lean_goal", Arguments: args})
	must(t, err)
	var reply struct {
		IsError bool `json:"isError"`
	}
	must(t, json.Unmarshal(raw, &reply))
	if reply.IsError || !bytes.Contains(raw, []byte(name+" = "+name)) || p.PeakLeanProcesses() != 2 {
		t.Fatalf("unexpected Lean goal or process count: %s, peak=%d", raw, p.PeakLeanProcesses())
	}
	s := p.session.(*lspSession)
	project := s.stage.project.path
	if len(readTest(t, filepath.Join(project, buildPath, "Challenge.olean"))) == 0 ||
		!bytes.Contains(readTest(t, filepath.Join(project, "lakefile.toml")), []byte(`moreServerArgs = ["-M", "4096", "-j", "2"]`)) {
		t.Fatal("missing minimal Lake staging")
	}
	base := fmt.Sprintf("/proc/%d", s.proc.child.Load().Pid)
	ns, err := os.Readlink(base + "/ns/net")
	must(t, err)
	host, err := os.Readlink("/proc/self/ns/net")
	must(t, err)
	if ns == host || bytes.Count(readTest(t, base+"/net/route"), []byte("\n")) != 1 {
		t.Fatal("MCP has host network or an IPv4 route")
	}
	argv := strings.Join(s.proc.cmd.Args, " ")
	for _, setting := range []string{"LEAN_LSP_MAX_OPEN_FILES 1", "LEAN_MCP_SCRATCH_SLOTS 0", "LEAN_REPL false"} {
		if !strings.Contains(argv, "--setenv "+setting+" ") {
			t.Fatal("missing MCP setting", setting)
		}
	}
}

func batchTarget(t *testing.T) verifier.Options {
	root := t.TempDir()
	o := hostTarget(t, root)
	o.SolutionPath = filepath.Join(root, "Solution")
	writeTest(t, filepath.Join(o.SolutionPath, "Main.lean"), []byte("import Challenge\ntheorem Solution.target : 1 = 1 := rfl\n"))
	return o
}

func hostSwitchWithBatch(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 4*time.Minute)
	defer cancel()
	b := hostBudget(t)
	p, dir := hostMCP(t, b, t.TempDir())
	for _, tool := range []string{"lean_goal", "lean_term_goal", "lean_diagnostic_messages", "lean_hover_info", "lean_completions", "lean_file_outline"} {
		if !LeanToolAllowed("formalizer", tool) {
			t.Fatal("missing MCP tool", tool)
		}
	}
	for _, tool := range []string{"lean_multi_attempt", "lean_declaration_file", "lean_build", "lean_run_code", "lean_unknown"} {
		if _, err := p.Dispatch(ctx, ToolRequest{Tool: tool}); !errors.Is(err, ErrToolNotAllowed) || p.session != nil {
			t.Fatal("unsafe tool reached MCP", tool, err)
		}
	}
	path := filepath.Join(dir, "b.lean")
	original := readTest(t, path)
	for _, bad := range []string{"#eval 1", "axiom bad : False", "example : 1 = 1 := by native_decide"} {
		writeTest(t, path, []byte(bad))
		if _, err := p.Dispatch(ctx, diagnostic("Solution/a.lean")); err == nil || !strings.Contains(err.Error(), "static_forbidden") || p.session != nil {
			t.Fatalf("sibling not screened before elaboration: %s: %v", bad, err)
		}
	}
	if _, err := os.Stat(filepath.Join(p.opts.Screen.RunRoot, proofDir, ".lsp_proj")); !os.IsNotExist(err) {
		t.Fatal("Lean staging started before static acceptance")
	}
	writeTest(t, path, original)
	full := observeLean(t, os.Getpid())
	hostGoal(t, ctx, p, "a")
	o := batchTarget(t)
	done := make(chan error, 1)
	go func() {
		defer close(done)
		_, err := hostBatch(ctx, b, o)
		done <- err
	}()
	// Join even when a later RPC assertion aborts the test.
	defer func() { cancel(); <-done }()
	select {
	case <-full:
	case err := <-done:
		t.Fatal("batch completed without overlap", err)
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}
	for _, file := range []string{"b", "a"} {
		old := p.session.(*lspSession).proc.cmd
		hostGoal(t, ctx, p, file)
		if old.ProcessState == nil || old == p.session.(*lspSession).proc.cmd {
			t.Fatal("switch did not reap the old namespace")
		}
	}
	must(t, <-done)
	must(t, p.Close())
	left, err := leanTree(os.Getpid())
	must(t, err)
	if len(left) != 0 {
		t.Fatal("surviving Lean descendants", left)
	}
}

// Both children run the same test binary. A pipe in each direction couples
// lifetimes, not permits: the only budget authority is production NewBudget.
func hostIndependentBudgets(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Minute)
	defer cancel()
	if role := os.Getenv("AR_V4_BUDGET_CHILD"); role != "" {
		trust := os.Getenv("AR_TRUST_DIR")
		if !slices.Equal(flag.Args(), []string{"--trust-dir", trust}) || trust == "" {
			t.Fatal("missing child trust root")
		}
		b := hostBudget(t)
		reader, writer := os.NewFile(3, "receive"), os.NewFile(4, "send")
		defer reader.Close()
		defer writer.Close()
		wait := func() { _, err := reader.Read(make([]byte, 1)); must(t, err) }
		signal := func() { _, err := writer.Write([]byte{1}); must(t, err) }
		switch role {
		case "mcp":
			p, _ := hostMCP(t, b, trust)
			hostGoal(t, ctx, p, "a")
			signal()
			wait()
		case "batch":
			o := batchTarget(t)
			policy := filepath.Join(trust, "clearance-policy.json")
			writeTest(t, policy, readTest(t, o.Clearance.PolicyPath))
			o.Clearance.PolicyPath = policy
			wait()
			lease, err := b.AcquireBatch(ctx)
			must(t, err)
			defer lease.Close()
			short, stop := context.WithTimeout(ctx, 250*time.Millisecond)
			defer stop()
			if extra, err := b.AcquireBatch(short); !errors.Is(err, context.DeadlineExceeded) {
				if extra != nil {
					extra.Close()
				}
				t.Fatal("fourth process permit escaped the other controller's lease", err)
			}
			a, err := verifier.Verify(ctx, o)
			must(t, err)
			if !a.ComparatorPass || !a.LeancheckerPass || !a.SandboxEnforced || a.Status != "verified" {
				t.Fatal(a)
			}
			signal()
		default:
			t.Fatal("unknown budget child")
		}
		return
	}
	readyR, readyW, err := os.Pipe()
	must(t, err)
	doneR, doneW, err := os.Pipe()
	must(t, err)
	elan := os.Getenv("ELAN_HOME")
	if elan == "" {
		elan = filepath.Join(os.Getenv("HOME"), ".elan")
	}
	var logs [2]bytes.Buffer
	var children []*exec.Cmd
	for i, role := range []string{"mcp", "batch"} {
		trust := t.TempDir()
		cmd := exec.CommandContext(ctx, os.Args[0], "-test.run=^TestHostV4ProofTools$/^independent-controllers$", "--", "--trust-dir", trust)
		cmd.Env = []string{"PATH=/usr/bin:/bin", "ELAN_HOME=" + elan, "AR_V6_TEST_LEAN_ROOT=" + hostLean(t),
			"AR_V4_BUDGET_CHILD=" + role, "HOME=" + t.TempDir(), "XDG_RUNTIME_DIR=" + t.TempDir(), "AR_TRUST_DIR=" + trust}
		cmd.ExtraFiles = [][]*os.File{{doneR, readyW}, {readyR, doneW}}[i]
		cmd.Stdout, cmd.Stderr = &logs[i], &logs[i]
		must(t, cmd.Start())
		children = append(children, cmd)
	}
	must(t, errors.Join(readyR.Close(), readyW.Close(), doneR.Close(), doneW.Close()))
	observeLean(t, children[0].Process.Pid, children[1].Process.Pid)
	for i, cmd := range children {
		if err := cmd.Wait(); err != nil {
			t.Errorf("controller %d: %v: %s", i, err, &logs[i])
		}
	}
}

const hostProof = "import Challenge\nnamespace Solution\ntheorem square : Example.square := by\n  exact fun _ => rfl\nend Solution\n"

func hostBaseline(t *testing.T) (SimplifyOptions, Authority) {
	t.Helper()
	r := runfixture.New(t)
	r.P.TargetDecl, r.P.ChallengeSHA256 = simplifyTarget, digest([]byte(simplifyChallenge))
	r.Put(t, admission.ChallengePath, []byte(simplifyChallenge))
	r.Rebind(t)
	card, err := admission.Admit(r.Dir, r.K.Config.PolicyPath)
	must(t, err)
	if !card.Admitted() {
		t.Fatal(card.Verdict)
	}
	auth := Authority{Policy: r.K.P, TrustDir: filepath.Dir(r.K.Config.PolicyPath)}
	must(t, os.Chmod(auth.TrustDir, 0700))
	writeTest(t, filepath.Join(auth.TrustDir, "keys/sweep.ed25519"), readTest(t, r.SweepKey))
	o := SimplifyOptions{RunDir: r.Dir, TrustDir: auth.TrustDir, PolicyPath: r.K.Config.PolicyPath, LeanRoot: hostLean(t)}
	dir := t.TempDir()
	writeTest(t, filepath.Join(dir, simplifyFile), []byte(hostProof))
	a, err := hostBatch(t.Context(), hostBudget(t), verifier.Options{LeanRoot: o.LeanRoot, Clearance: r.K.Config, Track: r.P.Track, ProblemID: r.P.ProblemID,
		ChallengePath: r.Path(admission.ChallengePath), SolutionPath: filepath.Join(dir, "Solution"), TargetDecl: r.P.TargetDecl, ChallengeDecl: r.P.ChallengeDecl})
	must(t, err)
	must(t, InitProofLogs(r.Dir))
	must(t, InitVault(r.Dir))
	_, err = AppendRunLedger(r.Dir, auth, RunLedgerEntry{RunID: r.P.RunID, Event: "import_event", Family: r.P.ProverFamily})
	must(t, err)
	files := map[string][]byte{simplifyFile: []byte(hostProof)}
	decls, err := paper.SolutionDeclarations(files)
	must(t, err)
	if len(decls) != 1 || decls[0].Name != a.ResolvedProofDecl {
		t.Fatal("unbound baseline graph", decls)
	}
	d := decls[0]
	node := ProofNode{LeanNode: LeanNode{ID: "target", Name: d.Name, Kind: d.Kind, File: d.File, Start: d.LineStart, End: d.LineEnd},
		LeanDeclID: d.Name, NodeRevision: 1, LeanStatementSHA256: digest([]byte(d.Signature)), Status: "verified", Critical: true,
		LiveSourcePath: proofDir + "/" + d.File, SourceSHA256: digest(files[d.File]), UpdatedUTC: a.TimestampUTC}
	graph := ProofGraph{SchemaVersion: ProofGraphSchema, Phase: "verified", GraphVersion: 1, CheckpointEvent: "proof_import", Nodes: []ProofNode{node}}
	meta := generationMeta{Stage4Mode: "imported_verified", ProverFamily: r.P.ProverFamily, ContributingFamilies: []string{r.P.ProverFamily}, Status: "proved", SimplifyOutcome: "pending"}
	audit := canonical(t, a)
	g := Generation{Solution: files, AuditReceipt: audit, ProofGraph: canonical(t, graph), RunMeta: canonical(t, meta),
		GuardState:      []byte(`{"waves_completed":0,"consecutive_stall_waves":0,"best_sorry_count":0,"status":"proved"}`),
		SimplifyState:   canonical(t, SimplifyState{SchemaVersion: SimplifyStateSchema, Status: "pending"}),
		SimplifyReceipt: canonical(t, SimplifyReceipt{SchemaVersion: SimplifyReceiptSchema, Outcome: "pending", BaselineAuditSHA256: digest(audit)}),
		Provenance: ProofProvenance{SchemaVersion: ProofProvenanceSchema, EngineVersion: version.BaseVersion(), RunID: r.P.RunID, ChallengeSHA256: r.P.ChallengeSHA256,
			ProverFamily: meta.ProverFamily, ContributingFamilies: meta.ContributingFamilies, Stage4Mode: meta.Stage4Mode, Status: meta.Status, Authoritative: true}}
	must(t, CommitGeneration(r.Dir, auth, g))
	return o, auth
}

func hostPolishRecovery(t *testing.T) {
	if args := flag.Args(); len(args) == 3 && args[0] == "crash-polish" {
		o := SimplifyOptions{RunDir: args[1], PolicyPath: args[2], TrustDir: filepath.Dir(args[2]), LeanRoot: hostLean(t)}
		m, err := AcquireRunMutationExclusive(o.RunDir)
		must(t, err)
		defer m.Close()
		_, err = m.simplify(t.Context(), o, simplifyTools{explore: runCompressor, verify: verifier.Verify, stop: func(point string) error {
			if point == graphName { // Solution and audit swapped, provenance still old
				return syscall.Kill(os.Getpid(), syscall.SIGKILL)
			}
			return nil
		}})
		t.Fatal("did not reach kill point", err)
	}
	o, auth := hostBaseline(t)
	before := snapshot(t, o.RunDir)
	stage := filepath.Join(o.RunDir, proofDir)
	ledger := filepath.Join(stage, ledgerName)
	cmd := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestHostV4ProofTools$/^polish-crash$", "--", "crash-polish", o.RunDir, o.PolicyPath)
	out, err := cmd.CombinedOutput()
	if err == nil || cmd.ProcessState == nil || cmd.ProcessState.Sys().(syscall.WaitStatus).Signal() != syscall.SIGKILL {
		t.Fatalf("expected SIGKILL at swap: %v: %s", err, out)
	}
	if string(readTest(t, filepath.Join(stage, prevDir, simplifyFile))) != hostProof ||
		!bytes.Contains(readTest(t, filepath.Join(stage, simplifyFile)), []byte(":= fun _ => rfl")) ||
		digest(readTest(t, filepath.Join(o.RunDir, "05_verify", auditName))) == before[auditName] {
		t.Fatal("missing distinct kernel-checked generations at prepared boundary")
	}
	if _, err := VerifyProvenance(o.RunDir, auth.Policy); !errors.Is(err, ErrRecoveryRequired) {
		t.Fatal("reader accepted torn generation", err)
	}
	for _, dir := range []string{prevDir, stagedDir} {
		if _, err := os.Lstat(filepath.Join(stage, dir, ledgerName)); !os.IsNotExist(err) {
			t.Fatal("ledger included in a replaceable generation", dir)
		}
	}
	prefix := readTest(t, ledger)
	st, err := os.Stat(ledger)
	must(t, err)
	must(t, RecoverCommit(o.RunDir, auth))
	must(t, RecoverCommit(o.RunDir, auth))
	p, err := VerifyProvenance(o.RunDir, auth.Policy)
	must(t, err)
	entries, err := VerifyRunLedger(o.RunDir, auth.Policy, p.RunID)
	must(t, err)
	now, err := os.Stat(ledger)
	must(t, err)
	if !os.SameFile(st, now) || !bytes.HasPrefix(readTest(t, ledger), prefix) || len(entries) != 3 || entries[1].Event != "simplify_launch" ||
		entries[2].Event != "simplify_rollback" || p.LedgerHeadSeq != 1 || p.LedgerHeadSHA256 != entries[0].Digest() {
		t.Fatal("lost append-only history", entries)
	}
	// Attempt reservation is durable, unlike the torn promotion.
	before[stateName] = digest(canonical(t, SimplifyState{SchemaVersion: SimplifyStateSchema, Status: "pending", Attempted: true}))
	if p.Status != "proved" || !maps.Equal(before, snapshot(t, o.RunDir)) {
		t.Fatal("full generation was not restored")
	}
}

func hostZeroDriftRollback(t *testing.T) {
	o, auth := hostBaseline(t)
	before := snapshot(t, o.RunDir)
	var rejected verifier.Receipt
	// Supply a shorter but well-typed false improvement. The comparator,
	// rollback, provenance and generation publication are all production code.
	tools := simplifyTools{
		explore: func(_ context.Context, s *simplifier) ([]string, error) {
			bad := []byte("import Challenge\ntheorem Solution.square : True := trivial\n")
			d, err := s.copySolution("snapshots/0", map[string][]byte{simplifyFile: bad})
			must(t, err)
			return []string{"stage2"}, d.Close()
		},
		verify: func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
			a, err := verifier.Verify(ctx, o)
			rejected = a
			return a, err
		},
	}
	m, err := AcquireRunMutationExclusive(o.RunDir)
	must(t, err)
	r, err := m.simplify(t.Context(), o, tools)
	must(t, errors.Join(err, m.Close()))
	p, err := VerifyProvenance(o.RunDir, auth.Policy)
	must(t, err)
	entries, err := VerifyRunLedger(o.RunDir, auth.Policy, p.RunID)
	must(t, err)
	if rejected.FailureCode != "STATEMENT_DRIFT" || !rejected.SandboxEnforced || r.Outcome != "rolled_back" || p.Status != "proved" ||
		r.FinalAuditSHA256 != before[auditName] || p.AuditReceiptSHA256 != before[auditName] || snapshot(t, o.RunDir)[simplifyFile] != before[simplifyFile] ||
		len(entries) != 3 || entries[2].Event != "simplify_rollback" {
		t.Fatalf("drift escaped rollback: %+v, %+v", rejected, r)
	}
}
