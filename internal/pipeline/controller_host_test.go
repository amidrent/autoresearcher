//go:build host_lean

package pipeline

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/tracks"
	"autoresearcher/internal/v6/verifier"
)

func TestHostV4ConcurrentPortfolioRPCs(t *testing.T)   { concurrentPortfolioRPCs(t, true) }
func TestHostV4SameSlugVaultAcrossEpochs(t *testing.T) { sameSlugVault(t, true) }

func TestHostKernelProof(t *testing.T) {
	t.Parallel()
	r := sample(t)
	// Also cover verifier.applyAuditOK's implicit Challenge namespace.
	src := []byte("namespace Challenge\n" + challenge + "end Challenge\n")
	r.Put(t, r.P.ChallengeFile, src)
	r.P.ChallengeSHA256 = digest(src)
	r.P.BudgetCap.MaxWaves = 1
	r.Rebind(t)
	admit(t, r)
	o := proofOptions(r, runaway+"printf %s "+shellArg(solution)+" > "+mainPath+"\nwave 1\nwait")
	o.PollInterval = 200 * time.Millisecond
	o.LeanRoot = os.Getenv("AR_V6_TEST_LEAN_ROOT")
	ctx, cancel := context.WithTimeout(t.Context(), 90*time.Second)
	defer cancel()
	m, err := ProofRun(ctx, o)
	must(t, err)
	if m.Status != proved || m.WavesUsed != 1 {
		t.Fatal(m)
	}
	dead(t, r)
	checkTestProvenance(t, r, proved)
	v := artifact[verifier.Receipt](t, r, auditPath)
	if !v.LeancheckerPass || !v.ComparatorPass || v.SandboxBackend != "bwrap-unshare-net" {
		t.Fatal(v)
	}
}

func TestHostKernelRejection(t *testing.T) {
	t.Parallel()
	f := proofFixture(t)
	admit(t, f)
	r := checkedProof(t, f)
	// Statically clean and well typed, but proves a different proposition.
	f.Put(t, mainPath, []byte(strings.Replace(solution, "∀ n : Nat, n = n := by intro n; rfl", "True := by trivial", 1)))
	o := r.verifierOptions(os.Getenv("AR_V6_TEST_LEAN_ROOT"))
	o.ReceiptPath = f.Path(auditPath)
	v, err := verifier.Verify(t.Context(), o)
	if err == nil || v.FailureCode != "STATEMENT_DRIFT" || !v.SandboxEnforced || v.SandboxBackend != "bwrap-unshare-net" {
		t.Fatalf("expected real statement drift, got %+v: %v", v, err)
	}
	if err := r.audit(); err == nil {
		t.Fatal("accepted rejected kernel receipt")
	}
}

// Only the model turn is scripted. Use real bwrap, translations, Lean,
// auditor, leanchecker, permits, Vault and generation commit on these inputs.
func TestHostV4BatchAndVault(t *testing.T) {
	for _, mode := range []string{"duplicate", "edited", "apollo"} {
		t.Run(mode, func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			r.P.BudgetCap.MaxWaves = 1
			r.P.BudgetCap.MaxWallMinutes = 4
			admit(t, r)
			o := proofOptions(r, "")
			o.LeanRoot = os.Getenv("AR_V6_TEST_LEAN_ROOT")
			repo, err := tracks.FindRepoRoot("")
			must(t, err)
			runners := filepath.Join(filepath.Dir(o.PolicyPath), "runners")
			must(t, os.Mkdir(runners, 0700))
			must(t, os.WriteFile(filepath.Join(runners, "ar-lean-lsp-bwrap.py"), load(t, filepath.Join(repo, "scripts/ar-lean-lsp-bwrap.py")), 0600))
			svc := engineServices{}
			events := watchGraph(t, r, &svc)
			second := make(chan struct{})
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				if req.Role == "critic" {
					return criticPASSReply(ctx, req)
				}
				if req.Role == "strategist" {
					branches := []proof.BlueprintBranch{testBranch("b01", testNode("base", "1 = 1"))}
					if mode == "duplicate" {
						branches = append(branches, testBranch("b02", testNode("base", "1 = 1")))
					}
					return novelty.Canonical(testPlan("blueprint", branches...))
				}
				if mode == "duplicate" {
					if strings.Contains(req.RWDir, "/b02/") {
						defer close(second)
					} else {
						select {
						case <-second:
						case <-ctx.Done():
							return nil, ctx.Err()
						}
					}
				}
				module := "import Challenge\nnamespace Solution.Vault.base\ntheorem fact : 1 = 1 := by rfl\nend Solution.Vault.base\n"
				if mode == "edited" {
					module = strings.Replace(module, "1 = 1 := by rfl", "∀ (x : ℕ), x < 0 := by sorry", 1)
				}
				if mode == "apollo" {
					module = strings.Replace(module, "by rfl", "by sorry", 1)
				}
				if err := os.WriteFile(filepath.Join(req.RWDir, "Vault/base.lean"), []byte(module), 0600); err != nil {
					return nil, err
				}
				return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte("import Solution.Vault.base\n"+solution), 0600)
			}
			m, err := runEngine(t.Context(), o, svc, time.Minute)
			if mode == "edited" {
				if !errors.Is(err, ErrGuardStop) || m.Status != barrier || slices.Contains(*events, "apollo:b01") || slices.Contains(*events, "vault_verify:b01") {
					t.Fatal("edited statement reached batch elaboration", m, err, *events)
				}
				g := artifact[proof.ProofGraph](t, r, graphPath)
				node := graphNode(&g, "b01:base")
				if node.Status != "falsified" || node.NodeRevision != 2 {
					t.Fatal(node)
				}
				runCheck(t, r, 5, 5, "")
				return
			}
			if err != nil {
				t.Fatalf("portfolio run: %v (%v)", err, *events)
			}
			idx, err := proof.VerifyVault(r.Dir, r.P.ChallengeSHA256)
			must(t, err)
			if len(idx.Entries) != 1 || idx.Entries[0].BranchID != "b01" || m.Status != proved || m.WavesUsed != 1 {
				t.Fatal("wrong Vault credit or proof status", m, idx, *events)
			}
			g := artifact[proof.ProofGraph](t, r, graphPath)
			if g.MaxConcurrentLeanProcs < 1 || g.MaxConcurrentLeanProcs > 3 || g.CheckpointEvent != "simplify_commit" || m.SimplifyOutcome == "pending" {
				t.Fatal("incomplete real generation", g, m)
			}
			if mode == "apollo" && !slices.Contains(*events, "apollo_apply:b01") {
				t.Fatal("no APOLLO repair", *events)
			}
			runCheck(t, r, 5, 0, "")
			t.Logf("mode=%s verified Vault=%d first=%s peak=%d polish=%s", mode, len(idx.Entries), idx.Entries[0].BranchID, g.MaxConcurrentLeanProcs, m.SimplifyOutcome)
		})
	}
}

// Exercise the actual MCP response format used at a recursive split. No
// model calls or network credentials are needed for a controller goal query.
func TestHostV4CaptureLeanGoal(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	o := proofOptions(r, "")
	o.LeanRoot = os.Getenv("AR_V6_TEST_LEAN_ROOT")
	root, err := openDir(r.Dir)
	must(t, err)
	defer root.Close()
	s := &run{root: root, policyPath: o.PolicyPath}
	must(t, s.liveAdmission(t.Context()))
	budget, err := proof.NewBudget()
	must(t, err)
	defer budget.Close()
	e, err := s.newProofEngine(o, engineServices{budget: budget}, time.Minute)
	must(t, err)
	e.falsifier.Runtime.RunnerDir = "" // repository-pinned launcher
	must(t, proof.InitProofLogs(r.Dir))
	must(t, proof.InitVault(r.Dir))
	b := newBranch("b01")
	b.plan = testBranch("b01", testNode("base", "∀ (n : Nat), n = n"))
	e.graph = e.newGraph()
	must(t, proof.VendorVaultIntoBranch(r.Dir, b.id()))
	body := []byte("import Challenge\nnamespace Solution.Main\ntheorem base (n : Nat) : n = n := by\n  sorry\nend Solution.Main\n")
	r.Put(t, branchDir(b.id())+"/Solution/Main.lean", body)
	q := splitTarget(b, map[string][]byte{"Solution/Main.lean": body}, r.P.TargetDecl)
	if q == nil || q.Line != 4 || q.Column != 3 {
		t.Fatal("wrong target", q)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
	defer cancel()
	must(t, e.captureGoal(ctx, e.screenOptions(b), q))
	if q.Goal != "n = n" || !slices.Contains(q.Hypotheses, "n : Nat") || e.peak.Load() < 1 || e.peak.Load() > 2 {
		t.Fatal("wrong goal or peak", q, e.peak.Load())
	}
	t.Logf("real MCP: goal=%q hypotheses=%q peak=%d", q.Goal, q.Hypotheses, e.peak.Load())
}

// The offline suite scales one minute down to milliseconds. Exercise the
// production minute and a poll interval longer than the budget on the host.
func TestHostRealWallDeadline(t *testing.T) {
	t.Parallel()
	r := sample(t)
	moonshot(t, r)
	o := proofOptions(r, "echo $$ > leader; sleep 120 & echo $! > child; wait")
	o.PollInterval = 90 * time.Second
	ctx, cancel := context.WithTimeout(t.Context(), 80*time.Second)
	defer cancel()
	start := time.Now()
	meta, err := ProofRun(ctx, o)
	duration := time.Since(start)
	expectStop(t, r, meta, err)
	if duration < time.Minute || duration > 75*time.Second || meta.WavesUsed != 0 || meta.WallMinutes != 1 {
		t.Fatal(duration, meta)
	}
}
