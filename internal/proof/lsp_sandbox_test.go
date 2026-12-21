package proof

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
)

func TestLakeStageImmutableAndPinned(t *testing.T) {
	root := t.TempDir()
	must(t, InitProofLogs(root))
	if _, err := newLakeStage(root, "../bad"); err == nil {
		t.Fatal("branch traversal")
	}
	s, err := newLakeStage(root, "b01")
	must(t, err)
	if s.project.path != filepath.Join(root, "04_proof/.lsp_proj/b01") {
		t.Fatal(s.project.path)
	}
	if _, err = newLakeStage(root, "b01"); !errors.Is(err, syscall.EWOULDBLOCK) {
		t.Fatal("shared staging", err)
	}
	for path, text := range map[string]string{"lean-toolchain": "test/lean:v1", "lakefile.toml": lakeProject, "Challenge.lean": testChallenge, buildPath + "/Challenge.olean": "trusted", "Solution/Main.lean": "import Challenge\n"} {
		must(t, s.publish(path, []byte(text)))
		st, err := os.Stat(filepath.Join(s.project.path, path))
		must(t, err)
		if st.Mode() != 0444 {
			t.Fatal(path, "writable")
		}
	}
	must(t, s.verify())
	for _, required := range []string{`moreServerArgs = ["-M", "4096", "-j", "2"]`, `roots = ["Solution"]`, `roots = ["Challenge"]`} {
		if !strings.Contains(lakeProject, required) {
			t.Fatal("missing Lake setting", required)
		}
	}
	if err = s.publish("Challenge.lean", []byte("different")); err == nil {
		t.Fatal("replaced readonly Challenge")
	}
	p := filepath.Join(s.project.path, "Solution/Main.lean")
	must(t, os.Chmod(p, 0600))
	writeTest(t, p, []byte("#eval 1"))
	if s.verify() == nil {
		t.Fatal("changed projection accepted")
	}
	must(t, s.close())
	if _, err = os.Stat(s.project.path); !os.IsNotExist(err) {
		t.Fatal("stale stage")
	}
}

func TestLakeStageCrashRecovery(t *testing.T) {
	root := t.TempDir()
	must(t, InitProofLogs(root))
	base := filepath.Join(root, proofDir, ".lsp_proj")
	for _, dir := range []string{"b01", "b01.build"} {
		writeTest(t, filepath.Join(base, dir, "stale.olean"), []byte("stale"))
	}
	s, err := newLakeStage(root, "b01")
	must(t, err)
	defer s.close()
	for _, path := range []string{"b01/stale.olean", "b01.build"} {
		if _, err = os.Lstat(filepath.Join(base, path)); !os.IsNotExist(err) {
			t.Fatal(path, err)
		}
	}
	must(t, os.Symlink(t.TempDir(), filepath.Join(base, "b02.build")))
	if _, err = newLakeStage(root, "b02"); err == nil {
		t.Fatal("cleaned an untrusted staging link")
	}
}

func TestLSPArgumentsAndRuntimePin(t *testing.T) {
	_, lean, _ := indexFixture(t)
	base := filepath.Dir(filepath.Dir(lean))
	writeTest(t, filepath.Join(base, "research/v6/do_not_duplicate_2026_12.json"), []byte("{}"))
	lib := filepath.Join(lean, ".lake/packages/mathlib", buildPath)
	must(t, os.MkdirAll(lib, 0700))
	for _, path := range []string{".venv/lib/python3.12/site-packages", "scripts", "engine/v6"} {
		must(t, os.MkdirAll(filepath.Join(base, path), 0700))
	}
	writeTest(t, filepath.Join(base, "scripts", launcherName), []byte("# test"))
	writeTest(t, filepath.Join(base, "engine/v6/sandbox.py"), []byte("# test"))
	r := ToolRuntime{RepoRoot: base}
	lr, err := loadLeanRuntime(r)
	must(t, err)
	defer lr.close()
	root := t.TempDir()
	must(t, InitProofLogs(root))
	s, err := newLakeStage(root, "fast_pass")
	must(t, err)
	defer s.close()
	for _, role := range []string{"formalizer", "simplify-editor", "simplify-finder"} {
		var b domainBinds
		args, err := s.serverArgs(lr, r, role, &b)
		must(t, err)
		text := strings.Join(args, " ")
		for _, setting := range []string{"--unshare-net", "--unshare-pid", "--die-with-parent", "--ro-bind-fd", "--setenv LEAN_LSP_MAX_OPEN_FILES 1", "--setenv LEAN_MCP_SCRATCH_SLOTS 0", "--setenv LEAN_REPL false", "--setenv LEAN_MCP_DISABLED_TOOLS", "lean_multi_attempt", "lean_declaration_file", "lean_build", "lean_run_code", "lean_profile_proof", "lean_redundant_hypotheses", "lean_verify", "lean_leansearch", "lean_loogle", "/opt/lake/packages/mathlib/.lake/build/lib/lean", "--serve " + role} {
			if !strings.Contains(text, setting) {
				t.Fatalf("%q not found in %s", setting, text)
			}
		}
		if strings.Contains(text, "lean_completions") != (role == "simplify-finder") || strings.Contains(text, base) || slices.Contains(args, "--bind-fd") || slices.Contains(args, "--bind") {
			t.Fatal("role or mount violation", args)
		}
		must(t, b.verify())
		b.close()
	}
	must(t, os.Rename(lib, lib+".bak"))
	must(t, os.Symlink(t.TempDir(), lib))
	if _, err = loadLeanRuntime(r); err == nil {
		t.Fatal("untrusted package root")
	}
}
func TestSolutionImports(t *testing.T) {
	files := map[string][]byte{"Solution/Main.lean": []byte("import Solution.Utils\n"), "Solution/Utils.lean": []byte("public import Solution.Vault.Fact\n"), "Solution/Vault/Fact.lean": []byte("import Challenge\n")}
	got, err := solutionImports(files, "Solution/Main.lean")
	must(t, err)
	if !slices.Equal(got, []string{"Solution/Vault/Fact.lean", "Solution/Utils.lean"}) {
		t.Fatal(got)
	}
	files["Solution/Vault/Fact.lean"] = []byte("import Solution.Main")
	if _, err = solutionImports(files, "Solution/Main.lean"); err == nil {
		t.Fatal("cycle accepted")
	}
	delete(files, "Solution/Utils.lean")
	if _, err = solutionImports(files, "Solution/Main.lean"); err == nil {
		t.Fatal("missing import accepted")
	}
}

func TestSolutionRootLayout(t *testing.T) {
	const source = "Solution/Solution.lean"
	for mod, want := range map[string]string{"Solution": "Solution.lean", "Solution.Solution": source} {
		files := map[string][]byte{source: []byte("import Challenge"), "Solution/Other.lean": []byte("import " + mod)}
		imports, err := solutionImports(files, "Solution/Other.lean")
		must(t, err)
		if !slices.Equal(imports, []string{source}) || stagedSolutionPath(files, imports[0]) != want {
			t.Fatal(mod, imports)
		}
	}
}

func TestProcTreeGuardCountsOSChildren(t *testing.T) {
	if _, err := countLeanProcs(-1); err == nil {
		t.Fatal("invalid PID accepted")
	}
	// A real process tree with separate sessions; counting the process group
	// or counting only the controller main thread would miss these children.
	path := filepath.Join(t.TempDir(), "lean")
	writeTest(t, path, readTest(t, "/usr/bin/sleep"))
	must(t, os.Chmod(path, 0700))
	for i := 1; i <= 3; i++ {
		cmd := exec.CommandContext(t.Context(), path, "120")
		cmd.SysProcAttr = &syscall.SysProcAttr{Setsid: true}
		must(t, cmd.Start())
		defer func() { cmd.Process.Kill(); cmd.Wait() }()
		n, err := countLeanProcs(os.Getpid())
		must(t, err)
		if n != i {
			t.Fatalf("expected %d, observed %d", i, n)
		}
	}
}
func TestInteractiveLeaseReleasedAfterWait(t *testing.T) {
	b := testBudget(t, t.TempDir())
	lease, err := b.AcquireInteractive(t.Context())
	must(t, err)
	cmd := exec.CommandContext(t.Context(), "/usr/bin/sleep", "120")
	must(t, cmd.Start())
	p := &domainProcess{cmd: cmd, statusDone: make(chan error, 1)}
	s := &lspSession{proc: p, lease: lease, cancel: func() { cmd.Process.Kill() }}
	done := make(chan error, 1)
	go func() { done <- s.close() }()
	time.Sleep(20 * time.Millisecond)
	if _, err = b.try([]int{0}); !errors.Is(err, syscall.EWOULDBLOCK) {
		t.Fatal("returned permit before status reader joined", err)
	}
	batch, err := b.AcquireBatch(t.Context())
	must(t, err)
	defer batch.Close()
	if batch.held[0].Name() != slotName(2) {
		t.Fatal("batch starvation")
	}
	p.statusDone <- nil
	must(t, <-done)
	if cmd.ProcessState == nil {
		t.Fatal("process not waited")
	}
	lease, err = b.try([]int{0, 1})
	must(t, err)
	must(t, lease.Close())
}

// Follow task children rather than process groups: both Python and inner
// bwrap can start sessions that escape a killpg of the controller's child.
func leanLineage(pid string) []string {
	base := "/proc/" + pid
	if comm, _ := os.ReadFile(base + "/comm"); string(comm) == "lean\n" {
		return []string{pid}
	}
	paths, _ := filepath.Glob(base + "/task/*/children")
	for _, path := range paths {
		raw, _ := os.ReadFile(path)
		for _, child := range strings.Fields(string(raw)) {
			if chain := leanLineage(child); len(chain) > 0 {
				return append(chain, pid)
			}
		}
	}
	return nil
}

func checkBatchCancel(t *testing.T, o BranchRepairOptions) {
	t.Helper()
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	done := make(chan error, 1)
	go func() {
		_, err := RepairBranchFile(ctx, o)
		done <- err
	}()
	var chain []string
	for len(chain) == 0 {
		select {
		case err := <-done:
			t.Fatal("no active Lean process observed", err)
		case <-time.After(10 * time.Millisecond):
			chain = leanLineage(strconv.Itoa(os.Getpid()))
		}
	}
	if permit, err := o.Budget.try([]int{2}); !errors.Is(err, syscall.EWOULDBLOCK) {
		cancel()
		if permit != nil {
			permit.Close()
		}
		<-done
		t.Fatal("batch slot not held", err)
	}
	cancel()
	wait, stop := context.WithTimeout(t.Context(), 5*time.Second)
	defer stop()
	permit, err := o.Budget.acquire(wait, []int{2})
	must(t, err)
	defer permit.Close()
	for _, pid := range chain[:len(chain)-1] {
		if _, err := os.Stat("/proc/" + pid); !os.IsNotExist(err) {
			t.Errorf("batch slot returned before reaping pid %s (chain %v)", pid, chain)
		}
	}
	if err := <-done; !errors.Is(err, context.Canceled) {
		t.Fatal("batch cancellation", err)
	}
}

func TestBranchRepairGate(t *testing.T) {
	p, path := proxyFixture(t, "formalizer")
	o := BranchRepairOptions{Screen: p.opts.Screen, Budget: p.opts.Budget, ChallengeSHA256: p.opts.ChallengeSHA256, Target: "Solution/Main.lean"}
	bad := o
	bad.Target = "Solution/../Challenge.lean"
	if _, err := RepairBranchFile(t.Context(), bad); !errors.Is(err, ErrInvalid) {
		t.Fatal("target escape", err)
	}
	writeTest(t, path, []byte("#eval 1"))
	if _, err := RepairBranchFile(t.Context(), o); err == nil || !strings.Contains(err.Error(), "static_forbidden") {
		t.Fatal("pre-batch screen missing", err)
	}
	if lean := os.Getenv("AR_V6_TEST_LEAN_ROOT"); lean != "" {
		t.Run("installed", func(t *testing.T) {
			t.Setenv("HOME", t.TempDir())
			t.Setenv("ELAN_HOME", "")
			must(t, os.Unsetenv("ELAN_HOME"))
			budget, err := NewBudget()
			must(t, err)
			defer budget.Close()
			o.Budget = budget
			o.Screen.Falsifier.Runtime.RuntimeRoot = filepath.Dir(filepath.Dir(lean))
			o.Screen.Falsifier.Authority = testAuthority(t)
			challenge := []byte("import Mathlib.Data.Real.Basic\ndef target : Prop := True\n")
			o.ChallengeSHA256 = digest(challenge)
			writeTest(t, filepath.Join(o.Screen.RunRoot, "01_intake/Challenge.lean"), challenge)
			helper := filepath.Join(filepath.Dir(path), "Helper.lean")
			writeTest(t, filepath.Join(filepath.Dir(path), "Solution.lean"), []byte("import Challenge\ndef rootFact : True := trivial\n"))
			writeTest(t, helper, []byte("import Solution\ntheorem helper : True := rootFact\n"))
			source := []byte("import Solution.Helper\n/-! Docstring. -/\nexample (x : ℝ) : 0 ≤ x^2 := by sorry\nexample (α β : Type) (f : α → β) (a b : α) (h : a = b) : f a = f b := by sorry\nexample : False := by sorry\n")
			writeTest(t, path, source)
			checkBatchCancel(t, o)
			res, err := RepairBranchFile(t.Context(), o)
			must(t, err)
			if !res.PartialProgress || res.CompiledOK || res.SorryAfter != 1 || res.Replacements["0"] != "positivity" || res.Replacements["1"] != "grind" || !bytes.Contains(res.Source, []byte("import Mathlib.Tactic.Positivity")) || !bytes.Equal(readTest(t, path), source) {
				t.Fatal(res.Replacements, string(res.Source))
			}
			t.Log("partial progress", res.SorryBefore, res.SorryAfter, res.Replacements)
			// With HOME isolated and ELAN_HOME unset, kernel replay needs the pinned
			// binaries on PATH, not the Elan proxies in ~/.elan/bin.
			lr, err := loadLeanRuntime(o.Screen.Falsifier.Runtime)
			must(t, err)
			defer lr.close()
			t.Setenv("PATH", filepath.Join(lr.toolchain.path, "bin")+string(os.PathListSeparator)+os.Getenv("PATH"))
			writeTest(t, helper, []byte("import Challenge\ntheorem helper : False := by sorry\n"))
			if _, err := RepairBranchFile(t.Context(), o); !errors.Is(err, ErrHelperFalsified) {
				t.Fatal("edited helper reached APOLLO", err)
			}
		})
	}
}

func TestDomainBPreflight(t *testing.T) {
	// Negative paths run on every offline build. An explicit host checkout
	// also exercises the exact same gate and the installed Lean MCP server.
	fixture, path := proxyFixture(t, "formalizer")
	opts := fixture.opts
	if _, err := frozenChallenge(opts.Screen.RunRoot, digest(nil)); err == nil {
		t.Fatal("unbound Challenge")
	}
	if _, err := ScreenFileHelpersBeforeElaboration(t.Context(), HelperScreenOptions{RunRoot: opts.Screen.RunRoot, BranchID: "bad"}); err == nil {
		t.Fatal("invalid branch")
	}
	if lean := os.Getenv("AR_V6_TEST_LEAN_ROOT"); lean != "" {
		t.Run("installed", func(t *testing.T) {
			b, err := NewBudget()
			must(t, err)
			defer b.Close()
			opts.Budget = b
			opts.Screen.Falsifier.Runtime.RuntimeRoot = filepath.Dir(filepath.Dir(lean))
			opts.Screen.Falsifier.Authority = testAuthority(t)
			challenge := "import Mathlib.Data.Real.Basic\ndef target : Prop := True\n"
			opts.ChallengeSHA256 = digest([]byte(challenge))
			writeTest(t, filepath.Join(opts.Screen.RunRoot, "01_intake/Challenge.lean"), []byte(challenge))
			writeTest(t, path, []byte("import Solution.Fact\ntheorem answer : True := by\n  sorry\n"))
			fact := filepath.Join(filepath.Dir(path), "Fact.lean")
			writeTest(t, filepath.Join(filepath.Dir(path), "Solution.lean"), []byte("import Challenge\ndef rootFact : True := trivial\n"))
			writeTest(t, fact, []byte("import Solution\ntheorem fact (x : ℝ) : x = x := by rfl\n"))
			p, err := NewToolProxy(opts)
			must(t, err)
			defer p.Close()
			ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
			defer cancel()
			for _, req := range []ToolRequest{diagnostic("Solution/Main.lean"), {Tool: "lean_goal", Arguments: map[string]any{"file_path": "Solution/Main.lean", "line": 3}}, diagnostic("Solution/Fact.lean"), diagnostic("Solution/Solution.lean")} {
				raw, err := p.Dispatch(ctx, req)
				must(t, err)
				var msg struct {
					IsError bool `json:"isError"`
				}
				must(t, json.Unmarshal(raw, &msg))
				t.Logf("%s %s", req.Tool, raw)
				if msg.IsError || bytes.Contains(raw, []byte(`"severity":"error"`)) || req.Tool == "lean_goal" && !bytes.Contains(raw, []byte("True")) {
					t.Fatal("unexpected MCP result", string(raw))
				}
			}
			if peak := p.PeakLeanProcesses(); peak < 1 || peak > 2 {
				t.Fatal("Lean count", peak)
			} else {
				t.Log("peak", peak)
			}
			must(t, p.Close())
			writeTest(t, fact, []byte("import Challenge\ntheorem fact (x : ℝ) : x < 0 := by sorry\n"))
			res, err := ScreenFileHelpersBeforeElaboration(ctx, opts.Screen)
			if !errors.Is(err, ErrHelperFalsified) || len(res.Records) != 1 || res.Records[0].NodeRevision != 2 {
				t.Fatal("unscreened batch edit", res, err)
			}
		})
	}
}
