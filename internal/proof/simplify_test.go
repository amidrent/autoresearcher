package proof

import (
	"bytes"
	"context"
	"encoding/base64"
	"errors"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"syscall"
	"testing"
	"testing/synctest"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/v6/verifier"
)

const simplifyFile = "Solution/Main.lean"
const simplifyTarget = "Solution.square"
const simplifyChallenge = "namespace Example\ndef square : Prop := ∀ x : Nat, x = x\nend Example\n"

func polishSource(steps int) []byte {
	var b strings.Builder
	b.WriteString("import Challenge\nnamespace Solution\ntheorem support : Example.square := fun _ => rfl\ntheorem square : Example.square := by\n")
	for i := range steps {
		fmt.Fprintf(&b, "  have _h%d : True := True.intro\n", i)
	}
	b.WriteString("  exact support\nend Solution\n")
	return []byte(b.String())
}

func polishAudit(files map[string][]byte) verifier.Receipt {
	var inventory []verifier.FileDigest
	for _, name := range slices.Sorted(maps.Keys(files)) {
		body := files[name]
		inventory = append(inventory, verifier.FileDigest{Path: name, SHA256: digest(body), LOC: len(sourceLines(body))})
	}
	return verifier.Receipt{SchemaVersion: "ar-v6.audit.v1", Status: "verified", ComparatorPass: true, LeancheckerPass: true,
		SandboxEnforced: true, SandboxBackend: "bwrap-unshare-net", ChallengePath: "Challenge.lean", ChallengeSHA256: digest([]byte(simplifyChallenge)),
		TargetDecl: simplifyTarget, ResolvedProofDecl: simplifyTarget, ChallengeDecl: "Example.square", ResolvedGoalDecl: "Example.square",
		SolutionFiles: inventory}
}

type polishFixture struct {
	*runfixture.Run
	auth     Authority
	opts     SimplifyOptions
	tools    simplifyTools
	baseline Generation
	verifies int
	turns    []string
}

func newPolish(t *testing.T, steps int, authoritative bool) *polishFixture {
	t.Helper()
	return polishFixtureWithSource(t, polishSource(steps), authoritative)
}

func polishFixtureWithSource(t *testing.T, body []byte, authoritative bool) *polishFixture {
	t.Helper()
	return polishFixtureWithFiles(t, map[string][]byte{simplifyFile: body}, authoritative)
}

func polishFixtureWithFiles(t *testing.T, files map[string][]byte, authoritative bool) *polishFixture {
	t.Helper()
	r := runfixture.New(t)
	r.P.TargetDecl = simplifyTarget
	r.P.ChallengeSHA256 = digest([]byte(simplifyChallenge))
	r.Put(t, admission.ChallengePath, []byte(simplifyChallenge))
	r.Rebind(t)
	card, err := admission.Admit(r.Dir, r.K.Config.PolicyPath)
	must(t, err)
	if !card.Admitted() {
		t.Fatal(card.Verdict)
	}
	auth := Authority{TrustDir: t.TempDir(), Policy: r.K.P}
	must(t, os.Chmod(auth.TrustDir, 0700))
	writeTest(t, filepath.Join(auth.TrustDir, "keys/sweep.ed25519"), []byte(base64.StdEncoding.EncodeToString(r.K.Priv["sweep"])+"\n"))
	must(t, InitProofLogs(r.Dir))
	must(t, InitVault(r.Dir))
	_, err = AppendRunLedger(r.Dir, auth, RunLedgerEntry{RunID: r.P.RunID, Event: "import_event", Family: r.P.ProverFamily})
	must(t, err)
	g := testGeneration(t, 1)
	g.Provenance.RunID, g.Provenance.ProverFamily, g.Provenance.Authoritative = r.P.RunID, r.P.ProverFamily, authoritative
	g.Provenance.ChallengeSHA256 = r.P.ChallengeSHA256
	g.RunMeta = canonical(t, generationMeta{ProverFamily: r.P.ProverFamily, ContributingFamilies: g.Provenance.ContributingFamilies, Stage4Mode: "imported_verified", SimplifyOutcome: "pending", Status: "proved", WavesUsed: 1, WallMinutes: 4})
	g.Solution = files
	g.AuditReceipt = canonical(t, polishAudit(files))
	g.SimplifyReceipt = canonical(t, SimplifyReceipt{SchemaVersion: SimplifyReceiptSchema, Outcome: "pending"})
	graph := sampleGraph()
	graph.Phase = "verified"
	decls, err := paper.SolutionDeclarations(g.Solution)
	must(t, err)
	for i, name := range []string{simplifyTarget, "Solution.support"} {
		n := &graph.Nodes[i]
		n.Name, n.LeanDeclID, n.Kind, n.Status = name, name, "theorem", "verified"
		n.File, n.LiveSourcePath, n.SourceSHA256 = simplifyFile, proofDir+"/"+simplifyFile, digest(files[simplifyFile])
		for _, d := range decls {
			if d.Name == name {
				n.Start, n.End = d.LineStart, d.LineEnd
				n.LeanStatementSHA256 = digest([]byte(d.Signature))
			}
		}
	}
	g.ProofGraph = canonical(t, graph)
	must(t, CommitGeneration(r.Dir, auth, g))
	budget, err := NewBudgetAtDir(t.TempDir())
	must(t, err)
	t.Cleanup(func() { budget.Close() })
	f := &polishFixture{Run: r, auth: auth, baseline: g, opts: SimplifyOptions{RunDir: r.Dir, TrustDir: auth.TrustDir, PolicyPath: r.K.Config.PolicyPath}, tools: simplifyTools{budget: budget}}
	f.tools.verify = func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
		f.verifies++
		if o.ChallengeDecl != r.P.ChallengeDecl || o.TargetDecl != r.P.TargetDecl || o.Timeout != Tier1Reserve || o.Clearance.ReplayArchive || o.Clearance.ClearancePath != r.Path(admission.ClearancePath) {
			t.Fatal("unbound verification", o)
		}
		assertBatchLease(t, budget)
		dir, err := PinDir(o.SolutionPath)
		must(t, err)
		defer dir.Close()
		candidate, err := harvestSolution(dir)
		must(t, err)
		return polishAudit(candidate), ctx.Err()
	}
	f.tools.explore = func(context.Context, *simplifier) ([]string, error) { return nil, nil }
	f.opts.Runner = func(context.Context, SimplifyTurn) ([]byte, error) {
		t.Fatal("unexpected model compute")
		return nil, nil
	}
	return f
}

func assertBatchLease(t *testing.T, b *Budget) {
	t.Helper()
	p, err := b.try([]int{2})
	if p != nil {
		p.Close()
	}
	if !errors.Is(err, syscall.EWOULDBLOCK) {
		t.Fatalf("missing batch lease: %v", err)
	}
}

func (f *polishFixture) run(t *testing.T) (SimplifyReceipt, error) {
	t.Helper()
	m, err := AcquireRunMutationExclusive(f.Dir)
	must(t, err)
	defer m.Close()
	return m.simplify(t.Context(), f.opts, f.tools)
}

func (f *polishFixture) stages(t *testing.T, candidates ...[]byte) {
	f.tools.explore = func(ctx context.Context, s *simplifier) ([]string, error) {
		d, ok := ctx.Deadline()
		if !ok || time.Until(d) > 2*time.Minute {
			t.Fatal("unbounded transform")
		}
		assertBatchLease(t, f.tools.budget)
		var state SimplifyState
		must(t, Decode(readTest(t, f.Path(proofDir+"/"+stateName)), &state))
		if !state.Attempted || state.Status != "pending" {
			t.Fatal("reservation not durable before transform")
		}
		var names []string
		for i, body := range candidates {
			files := maps.Clone(f.baseline.Solution)
			files[simplifyFile] = body
			dir, err := s.copySolution(fmt.Sprintf("snapshots/%d", i), files)
			must(t, err)
			must(t, dir.Close())
			names = append(names, fmt.Sprintf("stage%d", i+1))
		}
		return names, nil
	}
}

func (f *polishFixture) editor(t *testing.T, candidates ...[]byte) {
	tabName := regexp.MustCompile(`^[a-z0-9][a-z0-9._-]{0,31}$`)
	f.opts.Runner = func(ctx context.Context, turn SimplifyTurn) ([]byte, error) {
		if !tabName.MatchString(turn.ControllerTabID) {
			t.Fatalf("invalid Herdr tab name for %s pass %d: %q", turn.Role, turn.Pass, turn.ControllerTabID)
		}
		d, ok := ctx.Deadline()
		if !ok || time.Until(d) > Tier2Reserve || turn.Pass < 1 || turn.Pass > len(candidates) {
			t.Fatal("out of reserve", turn.Pass)
		}
		entries, err := VerifyRunLedger(f.Dir, f.auth.Policy, f.P.RunID)
		must(t, err)
		last := entries[len(entries)-1]
		if last.Event != "simplify_launch" || last.ControllerTabID != turn.ControllerTabID || last.Role != turn.Role || last.Family != turn.Family {
			t.Fatal("unsigned launch")
		}
		if !bytes.Equal(turn.EvidenceFiles["Challenge.lean"], []byte(simplifyChallenge)) || !bytes.Contains(turn.EvidenceFiles["skills/proof-simplify/SKILL.md"], []byte(SimplifyFindingsSchema)) {
			t.Fatal("wrong challenge or missing skill")
		}
		f.turns = append(f.turns, turn.Role+":"+turn.Family)
		id := fmt.Sprintf("p%d-f1", turn.Pass)
		if turn.Role == "simplify-finder" {
			if turn.Solution != nil || turn.RWDir != "" {
				t.Fatal("writable finder")
			}
			raw := turn.EvidenceFiles[simplifyFile]
			if turn.Pass == 2 && !bytes.Equal(raw, candidates[0]) {
				t.Fatal("pass 2 did not receive pass 1")
			}
			raw[0] = 'x' // copies, not controller-owned evidence
			return canonical(t, SimplifyFindings{SchemaVersion: SimplifyFindingsSchema, Findings: []SimplifyFinding{{FindingID: id, Axis: "tactics", File: simplifyFile, Start: 4, End: len(sourceLines(raw)) - 1, Recommendation: "Remove unused local proofs"}}}), nil
		}
		if turn.Role != "simplify-editor" || turn.Solution == nil || turn.RWDir == "" || len(turn.Findings.Findings) != 1 || turn.Findings.Findings[0].FindingID != id {
			t.Fatal("wrong editor input")
		}
		if readTest(t, filepath.Join(turn.RWDir, "Main.lean"))[0] == 'x' {
			t.Fatal("finder mutated solution")
		}
		must(t, turn.Solution.WriteAtomic("Main.lean", candidates[turn.Pass-1]))
		return canonical(t, map[string][]string{"findings_applied": {id}}), nil
	}
}

func (f *polishFixture) assertGeneration(t *testing.T, body []byte, receipt SimplifyReceipt) {
	t.Helper()
	p, err := VerifyProvenance(f.Dir, f.auth.Policy)
	must(t, err)
	entries, err := VerifyRunLedger(f.Dir, f.auth.Policy, f.P.RunID)
	must(t, err)
	if !p.Authoritative || p.Status != "proved" || p.LedgerHeadSeq != uint64(len(entries)) || p.LedgerHeadSHA256 != entries[len(entries)-1].Digest() || !slices.Equal(p.ContributingFamilies, []string{"google", "openai"}) {
		t.Fatal(p)
	}
	read := func(name string) []byte { return readTest(t, f.Path(proofDir+"/"+name)) }
	var meta generationMeta
	must(t, novelty.Decode(read(metaName), &meta))
	if meta.SimplifyOutcome != receipt.Outcome || meta.WallMinutes != 4 || meta.WavesUsed != 1 || !bytes.Equal(read(guardName), f.baseline.GuardState) {
		t.Fatal("proof budget drift", meta)
	}
	if !bytes.Equal(read(simplifyFile), body) || !bytes.Equal(read(simplifyName), canonical(t, receipt)) || receipt.FinalAuditSHA256 != p.AuditReceiptSHA256 || receipt.BaselineAuditSHA256 != digest(f.baseline.AuditReceipt) {
		t.Fatal("wrong generation", receipt)
	}
	var g ProofGraph
	must(t, Decode(read(graphName), &g))
	index, err := g.ProjectLeanIndex(f.Dir)
	must(t, err)
	if g.GraphVersion != 2 || g.CheckpointEvent != "simplify_commit" || index.Sources[simplifyFile] != string(body) || index.Nodes[0].End != len(sourceLines(body))-1 || !slices.Equal(index.Nodes[0].Deps, []string{"fact"}) {
		t.Fatal(g)
	}
	if _, err := os.Lstat(f.Path(proofDir + "/" + simplifyWork)); !os.IsNotExist(err) {
		t.Fatal("workspace survived commit")
	}
}

func TestSimplifyFinderSubDeadline(t *testing.T) {
	t.Run("shared editor reserve", func(t *testing.T) {
		synctest.Test(t, func(t *testing.T) {
			f := newPolish(t, 450, true)
			f.editor(t, polishSource(390), polishSource(300))
			run := f.opts.Runner
			f.opts.Runner = func(ctx context.Context, turn SimplifyTurn) ([]byte, error) {
				deadline, ok := ctx.Deadline()
				remaining := time.Until(deadline)
				if !ok || remaining <= 0 {
					t.Fatal("missing or expired deadline", turn.Role)
				}
				if turn.Role == "simplify-finder" {
					want := FinderLimit
					if turn.Pass == 2 {
						want = 4 * time.Minute
					}
					if remaining != want {
						t.Fatalf("pass %d finder: got %v, want %v", turn.Pass, remaining, want)
					}
					time.Sleep(remaining - time.Second) // use nearly the full finder budget
				} else if turn.Pass == 1 {
					if remaining < Tier2Reserve-FinderLimit {
						t.Fatal("editor inherited finder cap", remaining)
					}
					time.Sleep(remaining - 12*time.Minute) // virtual time; leave 12m for pass 2
				}
				return run(ctx, turn)
			}
			r, err := f.run(t)
			must(t, err)
			if r.Outcome != "promoted" || r.Tier2Passes != 2 || len(f.turns) != 4 {
				t.Fatal(r, f.turns)
			}
		})
	})
	t.Run("timeout rollback", func(t *testing.T) {
		synctest.Test(t, func(t *testing.T) {
			f := newPolish(t, 450, true)
			f.opts.Runner = func(ctx context.Context, turn SimplifyTurn) ([]byte, error) {
				if turn.Role != "simplify-finder" {
					t.Fatal(turn.Role)
				}
				start := time.Now()
				<-ctx.Done()
				if ctx.Err() != context.DeadlineExceeded || time.Since(start) != FinderLimit {
					t.Fatal("unexpected finder timeout", time.Since(start), ctx.Err())
				}
				return nil, ctx.Err()
			}
			r, err := f.run(t)
			must(t, err)
			if r.Outcome != "skipped_budget" || r.Tier2Passes != 1 {
				t.Fatal(r)
			}
			f.assertGeneration(t, polishSource(450), r)
			entries, err := VerifyRunLedger(f.Dir, f.auth.Policy, f.P.RunID)
			must(t, err)
			if entries[len(entries)-1].Event != "simplify_rollback" {
				t.Fatal("missing signed rollback")
			}
		})
	})
}

func TestSimplifyTimeoutContinuesTwoSemanticPasses(t *testing.T) {
	f := newPolish(t, 450, true)
	f.opts.EditorFamily = "openai"
	f.tools.explore = func(context.Context, *simplifier) ([]string, error) { return nil, context.DeadlineExceeded }
	f.editor(t, polishSource(390), polishSource(300))
	r, err := f.run(t)
	must(t, err)
	if r.Outcome != "promoted" || r.Tier1LOCBefore != 456 || r.Tier1LOCAfter != 456 || r.Tier2LOCBefore != 456 || r.Tier2LOCAfter != 306 || !r.AntiGolfPass || !r.Tier2Triggered || r.Tier2Passes != 2 || f.verifies != 2 || !slices.Equal(r.FindingsApplied, []string{"p1-f1", "p2-f1"}) {
		t.Fatal(r)
	}
	if !slices.Equal(f.turns, []string{"simplify-finder:google", "simplify-editor:openai", "simplify-finder:google", "simplify-editor:openai"}) {
		t.Fatal(f.turns)
	}
	f.assertGeneration(t, polishSource(300), r)
	before := snapshot(t, f.Dir)
	if _, err = f.run(t); err == nil || !maps.Equal(before, snapshot(t, f.Dir)) || f.verifies != 2 {
		t.Fatal("one-shot bypass")
	}
}

func TestSimplifyTier2RegressionKeepsVerifiedTier1(t *testing.T) {
	f := newPolish(t, 400, true)
	f.stages(t, polishSource(390), polishSource(370))
	f.editor(t, polishSource(375))
	r, err := f.run(t)
	must(t, err)
	if r.Outcome != "tier1_only" || r.Tier1LOCAfter != 376 || r.Tier2LOCAfter != 376 || r.Tier2Passes != 1 || f.verifies != 1 {
		t.Fatal(r, f.verifies)
	}
	f.assertGeneration(t, polishSource(370), r)
	entries, err := VerifyRunLedger(f.Dir, f.auth.Policy, f.P.RunID)
	must(t, err)
	if entries[len(entries)-1].Event != "simplify_rollback" {
		t.Fatal("missing signed rollback")
	}
}

func TestSimplifyCombinedFailureOnlyThenBisect(t *testing.T) {
	f := newPolish(t, 6, true)
	f.stages(t, polishSource(4), polishSource(2), polishSource(0))
	verify := f.tools.verify
	var attempts []int
	f.tools.verify = func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
		d, ok := ctx.Deadline()
		if !ok || time.Until(d) > 6*time.Minute {
			t.Fatal("unbounded combined verify")
		}
		a, err := verify(ctx, o)
		attempts = append(attempts, a.SolutionFiles[0].LOC)
		if len(attempts) == 1 {
			return a, errors.New("combined check failed")
		}
		return a, err
	}
	r, err := f.run(t)
	must(t, err)
	if !slices.Equal(attempts, []int{6, 10, 8}) || r.Outcome != "tier1_only" || r.Tier2Triggered {
		t.Fatal(attempts, r)
	}
	f.assertGeneration(t, polishSource(2), r)
}

// Exercise the production adapter with a missing runtime in offline L1.
// A host checkout with a populated pinned Lake tree can additionally run
// the exact bwrap -> Python -> bwrap Lean -> Go Verify path on this fixture.
func TestSimplifyCompressorRuntime(t *testing.T) {
	f := newPolish(t, 3, true)
	f.tools.explore = runCompressor
	f.opts.LeanRoot = t.TempDir()
	writeTest(t, filepath.Join(f.opts.LeanRoot, "lakefile.toml"), []byte("name = \"empty\""))
	r, err := f.run(t)
	must(t, err)
	if r.Outcome != "rolled_back" || f.verifies != 0 {
		t.Fatal("unsafe runtime accepted", r)
	}
	f.assertGeneration(t, polishSource(3), r)
	if root := os.Getenv("AR_TEST_LEAN_ROOT"); root != "" {
		t.Run("pinned host", func(t *testing.T) {
			body := bytes.Replace(polishSource(1), []byte("namespace Solution"), []byte("open Nat\nopen Nat\nnamespace Solution\nprivate theorem unused : True := by trivial"), 1)
			body = bytes.Replace(body, []byte("  exact support"), []byte("  have h := support\n  exact h"), 1)
			f := polishFixtureWithSource(t, body, true)
			f.opts.LeanRoot = root
			f.tools.budget = nil
			f.tools.explore = func(ctx context.Context, s *simplifier) ([]string, error) {
				stages, err := runCompressor(ctx, s)
				if err != nil {
					t.Fatalf("compressor: %+v", err)
				}
				t.Log("accepted transform stages", stages)
				for _, stage := range []string{"stage2b_tactic_chain_simplify", "stage4_prune_dead_private_decls", "stage5_prune_unused_imports"} {
					if !slices.Contains(stages, stage) {
						t.Errorf("missing real single-file trial %s", stage)
					}
				}
				return stages, err
			}
			f.tools.verify = func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
				f.verifies++
				audit, err := verifier.Verify(ctx, o)
				if err != nil {
					t.Fatalf("kernel: %v", err)
				}
				return audit, err
			}
			r, err := f.run(t)
			must(t, err)
			if r.Outcome != "tier1_only" || f.verifies != 1 || r.Tier1LOCAfter >= r.Tier1LOCBefore {
				t.Fatal(r)
			}
			f.assertGeneration(t, readTest(t, f.Path(proofDir+"/"+simplifyFile)), r)
		})
	}
}

func TestSimplifyVerificationTimeoutDoesNotBisect(t *testing.T) {
	f := newPolish(t, 310, true)
	f.stages(t, polishSource(40), polishSource(10))
	f.editor(t, polishSource(300))
	verify := f.tools.verify
	f.tools.verify = func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
		audit, err := verify(ctx, o)
		if f.verifies == 1 {
			return verifier.Receipt{}, context.DeadlineExceeded
		}
		return audit, err
	}
	r, err := f.run(t)
	must(t, err)
	if r.Outcome != "promoted" || r.Tier1LOCAfter != 316 || r.Tier2LOCAfter != 306 || r.Tier2Passes != 1 || f.verifies != 2 {
		t.Fatal(r, f.verifies)
	}
	f.assertGeneration(t, polishSource(300), r)
}

func TestSimplifyNoGainAndDeclarationOnlyGain(t *testing.T) {
	f := newPolish(t, 0, true)
	r, err := f.run(t)
	must(t, err)
	if r.Outcome != "no_gain" || len(r.FindingsApplied) != 0 || f.verifies != 1 || r.AntiGolfPass {
		t.Fatal(r)
	}
	f.assertGeneration(t, polishSource(0), r)
	body := bytes.Replace(polishSource(0), []byte("namespace Solution"), []byte("namespace Solution\nprivate theorem unused : True := trivial"), 1)
	f = polishFixtureWithSource(t, body, true)
	candidate := bytes.Replace(body, []byte("private theorem unused : True := trivial"), []byte(""), 1)
	f.stages(t, candidate)
	r, err = f.run(t)
	must(t, err)
	if r.Outcome != "tier1_only" || r.Tier1LOCBefore != r.Tier1LOCAfter || r.DeclsAfter != r.DeclsBefore-1 {
		t.Fatal(r)
	}
	f.assertGeneration(t, candidate, r)
}

func TestSimplifyRejectsUnboundEditorAndKernel(t *testing.T) {
	for _, mode := range []string{"unknown finder field", "missing ID", "invented ID", "unrelated range", "replaced directory", "wrong inventory", "wrong goal", "unchecked", "archive"} {
		t.Run(mode, func(t *testing.T) {
			f := newPolish(t, 300, true)
			f.stages(t, polishSource(296))
			f.editor(t, polishSource(1))
			runner := f.opts.Runner
			f.opts.Runner = func(ctx context.Context, turn SimplifyTurn) ([]byte, error) {
				data, err := runner(ctx, turn)
				if turn.Role == "simplify-finder" {
					switch mode {
					case "unknown finder field":
						return bytes.Replace(data, []byte("{"), []byte(`{"extra":0,`), 1), nil
					case "unrelated range":
						return canonical(t, SimplifyFindings{SchemaVersion: SimplifyFindingsSchema, Findings: []SimplifyFinding{{FindingID: "p1-f1", Axis: "tactics", File: simplifyFile, Start: 1, End: 2, Recommendation: "unrelated"}}}), nil
					}
				} else {
					switch mode {
					case "missing ID":
						return []byte(`{"findings_applied":[]}`), nil
					case "invented ID":
						return []byte(`{"findings_applied":["other"]}`), nil
					case "replaced directory":
						must(t, os.Rename(turn.RWDir, turn.RWDir+".old"))
						writeTest(t, filepath.Join(turn.RWDir, "Main.lean"), polishSource(1))
					}
				}
				return data, err
			}
			verify := f.tools.verify
			f.tools.verify = func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
				a, err := verify(ctx, o)
				if f.verifies == 2 {
					switch mode {
					case "wrong inventory":
						a.SolutionFiles[0].SHA256 = digest(nil)
					case "wrong goal":
						a.ResolvedGoalDecl = "different"
					case "unchecked":
						a.LeancheckerPass = false
					case "archive":
						a.Outcome = "archive_replay"
					}
				}
				return a, err
			}
			r, err := f.run(t)
			must(t, err)
			if r.Outcome != "tier1_only" || r.Tier2Passes != 1 {
				t.Fatal(r)
			}
			f.assertGeneration(t, polishSource(296), r)
		})
	}
}

func TestSimplifyRunnerTaskPacing(t *testing.T) {
	if Tier1Reserve != 8*time.Minute || Tier2Reserve != 25*time.Minute || FinderLimit != 8*time.Minute ||
		transformLimit != 2*time.Minute || verifyReserve != 6*time.Minute {
		t.Fatal("pacing must not change controller budgets")
	}
	files := map[string][]byte{
		"Challenge.lean":      bytes.Repeat([]byte("x\n"), 900),
		"Solution/Small.lean": []byte("x"),
		"Solution/Z.lean":     bytes.Repeat([]byte("x\n"), 301),
		"Solution/B.lean":     bytes.Repeat([]byte("x\n"), 210),
		"Solution/A.lean":     bytes.Repeat([]byte("x\n"), 210),
	}
	invalid := []string{"Solution/.hidden.lean", "Solution/../evil.lean", "Solution/x\ry.lean", "Solution/x\ny.lean"}
	for _, name := range invalid {
		files[name] = bytes.Repeat([]byte("x\n"), 900)
	}
	const largest = "Solution/Z.lean: 301 LOC\nSolution/A.lean: 210 LOC\nSolution/B.lean: 210 LOC"
	for _, tc := range []struct {
		role       string
		pass, secs int
		want, omit []string
	}{
		{"simplify-finder", 1, 480, []string{"before 70%", "> 500 LOC", "> 200 LOC first", "25–45 non-overlapping", "all five axes", "12–18%", largest, "Solution/Small.lean: 1 LOC"}, []string{"before 50%", "Challenge.lean"}},
		{"simplify-finder", 2, 480, []string{"before 50%", "Do not scan small modules", "top 2–3 largest", "8–15", largest}, []string{"before 70%", "Solution/Small.lean", "Challenge.lean"}},
		{"simplify-editor", 1, 1500, []string{"Batch per file", "<= 6 minutes", "optional Pass 2", "findings_applied"}, []string{"Solution/Z.lean"}},
		{"simplify-editor", 2, 1500, []string{"Batch per file", ">= 5 minutes", "comparator + leanchecker", "findings_applied"}, []string{"<= 6 minutes", "optional Pass 2"}},
	} {
		turn := SimplifyTurn{Role: tc.role, Pass: tc.pass, TargetDecl: simplifyTarget, EvidenceFiles: files}
		task, secs, err := turn.RunnerTask(context.Background())
		if err != nil || secs != tc.secs {
			t.Fatal(task, secs, err)
		}
		for _, text := range tc.want {
			if !strings.Contains(task, text) {
				t.Errorf("missing %q in %q", text, task)
			}
		}
		for _, text := range append(tc.omit, invalid...) {
			if strings.Contains(task, text) {
				t.Errorf("unexpected %q in %q", text, task)
			}
		}
	}
}

func TestSimplifyGates(t *testing.T) {
	if Tier1Reserve != 480*time.Second || Tier2Reserve != 25*time.Minute || FinderLimit != 8*time.Minute || transformLimit+verifyReserve != Tier1Reserve {
		t.Fatal("changed reserve")
	}
	synctest.Test(t, func(t *testing.T) {
		for _, tc := range []struct{ minutes, want int }{{0, 8}, {25, 8}, {24, 8}, {18, 6}, {12, 4}, {-1, 0}} {
			ctx := context.Background()
			if tc.minutes != 0 {
				var cancel context.CancelFunc
				ctx, cancel = context.WithTimeout(ctx, time.Duration(tc.minutes)*time.Minute)
				defer cancel()
			}
			if got := finderBudget(ctx); got != time.Duration(tc.want)*time.Minute {
				t.Errorf("remaining %dm: got %v, want %dm", tc.minutes, got, tc.want)
			}
		}
	})
	for _, m := range []paper.SolutionMetrics{{SolutionLOC: 301}, {CaseSplitCount: 12}, {RepetitionGroupCount: 1}} {
		if !triggerTier2(m) {
			t.Fatal(m)
		}
	}
	if triggerTier2(paper.SolutionMetrics{SolutionLOC: 300, CaseSplitCount: 11}) {
		t.Fatal("spurious Tier 2")
	}
	cases := []struct {
		name                 string
		promoted             bool
		entry, before, after int
		remaining            time.Duration
		want                 bool
	}{
		{"not promoted", false, 400, 400, 360, verifyReserve, false},
		{"below reserve", true, 400, 400, 360, verifyReserve - time.Nanosecond, false},
		{"no reduction", true, 400, 400, 400, verifyReserve, false},
		{"increase", true, 400, 400, 401, verifyReserve, false},
		{"legacy ten percent at reserve", true, 400, 400, 360, verifyReserve, true},
		{"legacy after 300 veto", true, 400, 400, 300, verifyReserve, false},
		{"post-tier1 500 from pre-tier1 550", true, 500, 500, 485, verifyReserve, false},
		{"entry 500 to 451 below ten percent", true, 500, 500, 451, verifyReserve, false},
		{"entry 500 to 450 at ten percent", true, 500, 500, 450, verifyReserve, true},
		{"entry 501 to 490 above two percent", true, 501, 501, 490, verifyReserve, true},
		{"entry 501 to 491 below two percent", true, 501, 501, 491, verifyReserve, false},
		{"entry 600 to 300 at reserve no veto", true, 600, 600, 300, verifyReserve, true},
		{"entry 600 to 300 below reserve", true, 600, 600, 300, verifyReserve - time.Nanosecond, false},
		{"entry 600 to 590 below two percent", true, 600, 600, 590, verifyReserve, false},
		{"entry 1937 to 1922 gain fifteen", true, 1937, 1937, 1922, verifyReserve, true},
		{"entry 1937 to 1923 gain fourteen", true, 1937, 1937, 1923, verifyReserve, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := secondPass(tc.promoted, tc.entry, tc.before, tc.after, tc.remaining); got != tc.want {
				t.Fatalf("secondPass(%v, %d, %d, %d, %v) = %v, want %v", tc.promoted, tc.entry, tc.before, tc.after, tc.remaining, got, tc.want)
			}
		})
	}
}

func TestSimplifyAntiGolf(t *testing.T) {
	line := "-- " + strings.Repeat("λ", 118) + "\n"
	base := string(polishSource(2))
	good := string(polishSource(0))
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	for _, tc := range []struct {
		name, from, to string
		valid          bool
	}{
		{"real gain", base, good, true},
		{"120 characters", base, "--" + strings.Repeat("λ", 118) + "\n" + good, true},
		{"old long shifted", base + line, good + line, true},
		{"added long", base, line + good, false},
		{"modified shorter still long", line[:len(line)-1] + "x\n" + base, line + good, false},
		{"duplicated long", line + base, line + line + good, false},
		{"old longer elsewhere", line + base, line + good + strings.Repeat(" ", 121), false},
		{"comment", base + "/- remove /- foo -/ me -/\n", base, false},
		{"trivia", base + "\n", strings.Replace(base, "  exact", "  /- x -/ exact", 1), false},
		{"chained", base, strings.Replace(good, "exact support", "skip; exact support", 1), false},
		{"leading continuation", base, strings.Replace(good, "exact support", "skip\n  ; exact support", 1), false},
		{"leading packed", base, strings.Replace(good, "exact support", "skip\n  ; skip; exact support", 1), false},
		{"packed", strings.Replace(base, "exact support", "skip; exact support", 1), strings.Replace(good, "exact support", "skip; skip; exact support", 1), false},
		{"more chained lines", strings.Replace(base, "exact support", "skip; skip; exact support", 1), strings.Replace(good, "exact support", "skip; skip\n  skip; exact support", 1), false},
		{"unmask combinator", strings.Replace(base, "exact support", "skip <;> exact support", 1), strings.Replace(good, "exact support", "skip; exact support", 1), false},
		{"string separators", base, strings.Replace(good, "end Solution", "private def text := \"; ; <;>\"\nend Solution", 1), true},
		{"combinator", base, strings.Replace(good, "exact support", "skip <;> exact support", 1), false},
		{"only commented chains", base, good + "-- skip; rfl <;> trivial", true},
		{"rename public", base, strings.ReplaceAll(good, "support", "newName"), false},
		{"privatize public", base, strings.Replace(good, "theorem support", "private theorem support", 1), false},
		{"inline public", base, strings.Replace(good, "exact support", "exact fun _ => rfl", 1), false},
		{"rename target", base, strings.Replace(good, "theorem square", "theorem square2", 1), false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			err := antiGolf(module(tc.from), module(tc.to), simplifyTarget, []string{"f"}, nil)
			if (err == nil) != tc.valid {
				t.Fatalf("valid=%v, err=%v", tc.valid, err)
			}
		})
	}
	f := map[string]SimplifyFinding{"known": {File: simplifyFile, Start: 1, End: 2}}
	for _, ids := range [][]string{nil, {"unknown"}, {"known"}, {"known", "known"}} {
		if antiGolf(module(base), module(good), simplifyTarget, ids, f) == nil {
			t.Fatal("untraced finding", ids)
		}
	}
}

func TestSimplifyGolfRejectedBeforeTier2Verify(t *testing.T) {
	f := newPolish(t, 310, true)
	f.editor(t, bytes.Replace(polishSource(1), []byte("exact support"), []byte("; skip; exact support"), 1))
	r, err := f.run(t)
	must(t, err)
	if r.Outcome != "rolled_back" || r.Tier2Passes != 1 || f.verifies != 1 {
		t.Fatal("expected only Tier 1 verification", r, f.verifies)
	}
	f.assertGeneration(t, polishSource(310), r)
}

func TestSimplifyModulePrivateBridges(t *testing.T) {
	main := func(steps int) []byte {
		body := bytes.Replace(polishSource(steps), []byte("import Challenge"), []byte("import Solution.A\nimport Solution.B"), 1)
		return bytes.Replace(body, []byte("fun _ => rfl"), []byte("fun x => Eq.trans (viaA x) (viaB x)"), 1)
	}
	files := map[string][]byte{simplifyFile: main(3)}
	for _, mod := range []string{"A", "B"} {
		files["Solution/"+mod+".lean"] = []byte(fmt.Sprintf(`import Challenge
namespace Solution
lemma base%[1]s : Example.square := fun _ => rfl
private lemma aux : Example.square := base%[1]s
lemma via%[1]s : Example.square := aux
end Solution
`, mod))
	}
	for _, mod := range []string{"A", "B"} {
		inlined := maps.Clone(files)
		file := "Solution/" + mod + ".lean"
		inlined[file] = bytes.Replace(files[file], []byte(":= base"+mod), []byte(":= fun _ => rfl"), 1)
		if err := antiGolf(files, inlined, simplifyTarget, []string{"edit"}, nil); err == nil || !strings.Contains(err.Error(), "Solution.base"+mod) {
			t.Fatal("lost public dependency behind private bridge", mod, err)
		}
	}
	f := polishFixtureWithFiles(t, files, true)
	f.stages(t, main(0))
	r, err := f.run(t)
	must(t, err)
	if r.Outcome != "tier1_only" {
		t.Fatal(r)
	}
	f.assertGeneration(t, main(0), r)
	var graph ProofGraph
	must(t, Decode(readTest(t, f.Path(proofDir+"/"+graphName)), &graph))
	byID := map[string]ProofNode{}
	for _, n := range graph.Nodes {
		byID[n.ID] = n
	}
	for _, mod := range []string{"A", "B"} {
		via := byID["lean:Solution.via"+mod]
		if len(via.Deps) != 1 {
			t.Fatal(via)
		}
		aux := byID[via.Deps[0]]
		if aux.Name != "Solution.aux" || aux.File != via.File || !slices.Equal(aux.Deps, []string{"lean:Solution.base" + mod}) {
			t.Fatal("cross-module dependency", via, aux)
		}
	}
}

func TestSimplifyPreservesHistoricalNodeIDs(t *testing.T) {
	f := newPolish(t, 4, true)
	var graph ProofGraph
	must(t, Decode(f.baseline.ProofGraph, &graph))
	graph.GraphVersion++
	const name = "Solution.extracted"
	history := ProofNode{LeanNode: LeanNode{ID: "lean:" + name, Name: name, Kind: "lemma"}, Status: "falsified",
		NodeRevision: 1, LeanStatementSHA256: digest([]byte("False")), UpdatedUTC: testTime}
	graph.Nodes = append(graph.Nodes, history)
	f.baseline.ProofGraph = canonical(t, graph)
	must(t, CommitGeneration(f.Dir, f.auth, f.baseline))
	body := bytes.Replace(polishSource(0), []byte("theorem square"), []byte("private lemma extracted : Example.square := support\ntheorem square"), 1)
	f.stages(t, bytes.Replace(body, []byte("exact support"), []byte("exact extracted"), 1))
	r, err := f.run(t)
	must(t, err)
	_, err = VerifyProvenance(f.Dir, f.auth.Policy)
	must(t, err)
	must(t, Decode(readTest(t, f.Path(proofDir+"/"+graphName)), &graph))
	if r.Outcome != "tier1_only" || len(graph.Nodes) != 4 || !bytes.Equal(canonical(t, history), canonical(t, graph.Nodes[2])) {
		t.Fatal("historical node lost", r, graph)
	}
	added := graph.Nodes[3]
	if added.ID == history.ID || added.Name != name || added.Status != "verified" || !slices.Equal(graph.Nodes[0].Deps, []string{added.ID}) {
		t.Fatal("invalid extracted helper", graph)
	}
}

func TestSimplifyPreCommitErrorClosesLaunch(t *testing.T) {
	f := newPolish(t, 3, true)
	f.stages(t, polishSource(1))
	verify := f.tools.verify
	f.tools.verify = func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
		audit, err := verify(ctx, o)
		f.Put(t, admission.ChallengePath, []byte("-- changed during verification\n"))
		return audit, err
	}
	if _, err := f.run(t); !errors.Is(err, ErrInvalid) || !strings.Contains(err.Error(), "challenge changed") {
		t.Fatal("missed publication failure", err)
	}
	if _, err := os.Lstat(f.Path(proofDir + "/" + simplifyWork)); !os.IsNotExist(err) {
		t.Fatal("workspace survived failed publication", err)
	}
	entries, err := VerifyRunLedger(f.Dir, f.auth.Policy, f.P.RunID)
	must(t, err)
	if len(entries) != 3 || entries[1].Event != "simplify_launch" || entries[2].Event != "simplify_rollback" {
		t.Fatal("unclosed attempt", entries)
	}
	p, err := VerifyProvenance(f.Dir, f.auth.Policy)
	must(t, err)
	if p.Status != "proved" || p.LedgerHeadSeq != 1 || p.AuditReceiptSHA256 != digest(f.baseline.AuditReceipt) {
		t.Fatal("lost verified baseline", p)
	}
}

func TestSimplifyPostHeadLedgerGuard(t *testing.T) {
	for _, event := range []string{"recovery_preserved_proved", "simplify_launch", "simplify_rollback"} {
		t.Run(event, func(t *testing.T) {
			f := newPolish(t, 3, true)
			entry := RunLedgerEntry{RunID: f.P.RunID, Event: event}
			if event == "simplify_launch" {
				entry.Role = "compressor"
			}
			_, err := AppendRunLedger(f.Dir, f.auth, entry)
			must(t, err)
			p, err := VerifyProvenance(f.Dir, f.auth.Policy)
			must(t, err)
			if p.LedgerHeadSeq != 1 {
				t.Fatal("expected post-head event")
			}
			f.stages(t, polishSource(1))
			if event != "recovery_preserved_proved" {
				f.tools.explore = func(context.Context, *simplifier) ([]string, error) {
					t.Fatal("signed attempt ignored despite pending state")
					return nil, nil
				}
			}
			r, err := f.run(t)
			must(t, err)
			entries, err := VerifyRunLedger(f.Dir, f.auth.Policy, f.P.RunID)
			must(t, err)
			if event == "recovery_preserved_proved" {
				if r.Outcome != "tier1_only" || f.verifies != 1 || len(entries) != 3 || entries[2].Event != "simplify_launch" {
					t.Fatal("recovery consumed fresh attempt", r, entries)
				}
				f.assertGeneration(t, polishSource(1), r)
			} else if r.Outcome != "pending" || f.verifies != 0 || entries[len(entries)-1].Event != "simplify_rollback" {
				t.Fatal("expected recovery only", r, entries)
			}
		})
	}
}

func TestSimplifyFailClosedInputs(t *testing.T) {
	for _, name := range []string{"06_paper", "07_referee", "dangling", "non-authoritative", "wrong finder", "wrong editor", "forged", "stale scorecard", "wrong trust root"} {
		t.Run(name, func(t *testing.T) {
			f := newPolish(t, 2, name != "non-authoritative")
			switch name {
			case "06_paper", "07_referee":
				must(t, os.Mkdir(f.Path(name), 0700))
			case "dangling":
				must(t, os.Symlink("missing", f.Path("07_referee")))
			case "wrong finder":
				f.opts.FinderFamily = "anthropic"
			case "wrong editor":
				f.opts.EditorFamily = "other"
			case "forged":
				f.Put(t, proofDir+"/"+provenanceName, []byte("{}"))
			case "stale scorecard":
				f.Put(t, admission.ScorecardPath, []byte("{}"))
			case "wrong trust root":
				f.opts.TrustDir = t.TempDir()
			}
			before := snapshot(t, f.Dir)
			if _, err := Simplify(t.Context(), f.opts); err == nil || !maps.Equal(before, snapshot(t, f.Dir)) {
				t.Fatal("unauthorized mutation", err)
			}
			entries, err := VerifyRunLedger(f.Dir, f.auth.Policy, f.P.RunID)
			must(t, err)
			if len(entries) != 1 {
				t.Fatal("unauthorized launch")
			}
		})
	}
}

func TestSimplifyCrashRecoveryNeverRepeats(t *testing.T) {
	points := append([]string{"snapshot", "staged", "prepared", "old_solution", "new_solution"}, generationNames...)
	for _, point := range append(points, "committed") {
		t.Run(point, func(t *testing.T) {
			f := newPolish(t, 3, true)
			f.stages(t, polishSource(1))
			f.tools.stop = func(step string) error {
				if step == point {
					return simulatedCrash
				}
				return nil
			}
			if _, err := f.run(t); !errors.Is(err, simulatedCrash) {
				t.Fatal("missed crash boundary", err)
			}
			f.tools.explore = func(context.Context, *simplifier) ([]string, error) { t.Fatal("repeated compute"); return nil, nil }
			f.tools.stop = nil
			r, err := f.run(t)
			must(t, err)
			p, err := VerifyProvenance(f.Dir, f.auth.Policy)
			must(t, err)
			if p.Status != "proved" || f.verifies != 1 {
				t.Fatal("lost proof or repeated computation")
			}
			if point == "committed" {
				f.assertGeneration(t, polishSource(1), r)
				return
			}
			if r.Outcome != "pending" || p.LedgerHeadSeq != 1 || p.AuditReceiptSHA256 != digest(f.baseline.AuditReceipt) || !bytes.Equal(readTest(t, f.Path(proofDir+"/"+simplifyFile)), polishSource(3)) {
				t.Fatal("did not restore X", r)
			}
			_, err = f.run(t)
			must(t, err)
			entries, err := VerifyRunLedger(f.Dir, f.auth.Policy, f.P.RunID)
			must(t, err)
			if len(entries) != 3 || entries[1].Event != "simplify_launch" || entries[2].Event != "simplify_rollback" {
				t.Fatal("ledger truncated or recovery repeated")
			}
		})
	}
}

func TestSimplifyPass1RetainedOnPass2Failures(t *testing.T) {
	const baseline, pass1, pass2 = 600, 500, 400
	for _, mode := range []string{"kernel rejection", "anti-golf rejection", "deadline exceeded", "empty findings", "editor empty applied", "no strict improvement"} {
		t.Run(mode, func(t *testing.T) {
			f := newPolish(t, baseline, true)
			candidate2 := polishSource(pass2)
			switch mode {
			case "anti-golf rejection":
				candidate2 = bytes.Replace(candidate2, []byte("theorem support"), []byte("theorem renamedSupport"), 1)
			case "no strict improvement":
				candidate2 = polishSource(pass1)
			}
			f.editor(t, polishSource(pass1), candidate2)
			switch mode {
			case "empty findings":
				runner := f.opts.Runner
				f.opts.Runner = func(ctx context.Context, turn SimplifyTurn) ([]byte, error) {
					if turn.Role == "simplify-finder" && turn.Pass == 2 {
						return canonical(t, SimplifyFindings{SchemaVersion: SimplifyFindingsSchema, Findings: []SimplifyFinding{}}), nil
					}
					return runner(ctx, turn)
				}
			case "editor empty applied":
				runner := f.opts.Runner
				f.opts.Runner = func(ctx context.Context, turn SimplifyTurn) ([]byte, error) {
					data, err := runner(ctx, turn)
					if turn.Role == "simplify-editor" && turn.Pass == 2 {
						return []byte(`{"findings_applied":[]}`), err
					}
					return data, err
				}
			}
			verify := f.tools.verify
			f.tools.verify = func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
				audit, err := verify(ctx, o)
				if f.verifies != 3 {
					return audit, err
				}
				switch mode {
				case "kernel rejection":
					return verifier.Receipt{}, errors.New("kernel rejected helper")
				case "deadline exceeded":
					return verifier.Receipt{}, context.DeadlineExceeded
				}
				return audit, err
			}
			r, err := f.run(t)
			must(t, err)
			if r.Outcome != "promoted" || !r.AntiGolfPass || !slices.Equal(r.FindingsApplied, []string{"p1-f1"}) || r.Tier2Passes != 2 || r.Tier2LOCAfter != pass1+6 || r.Tier1LOCBefore != baseline+6 || r.Tier2LOCBefore != baseline+6 {
				t.Fatal("lost pass 1 retention", r)
			}
			wantVerifies := 3
			if mode != "kernel rejection" && mode != "deadline exceeded" {
				wantVerifies = 2
			}
			if f.verifies != wantVerifies {
				t.Fatal("unexpected verification count", f.verifies, r)
			}
			f.assertGeneration(t, polishSource(pass1), r)
			entries, err := VerifyRunLedger(f.Dir, f.auth.Policy, f.P.RunID)
			must(t, err)
			hasRollback := entries[len(entries)-1].Event == "simplify_rollback"
			if mode == "empty findings" {
				if hasRollback {
					t.Fatal("empty findings must not append rollback")
				}
			} else if !hasRollback {
				t.Fatal("missing signed rollback", entries[len(entries)-1])
			}
		})
	}
	t.Run("protected public decl", func(t *testing.T) {
		withMarker := func(steps int, value string) []byte {
			return bytes.Replace(polishSource(steps), []byte("namespace Solution\n"), []byte("namespace Solution\ndef marker := "+value+"\n"), 1)
		}
		baselineBody := withMarker(600, "(1 : Nat)")
		pass1Body := withMarker(500, "(1 : Nat)")
		candidate2 := withMarker(400, "true")
		f := polishFixtureWithSource(t, baselineBody, true)
		f.editor(t, pass1Body, candidate2)
		r, err := f.run(t)
		must(t, err)
		if r.Outcome != "promoted" || !r.AntiGolfPass || !slices.Equal(r.FindingsApplied, []string{"p1-f1"}) || r.Tier2Passes != 2 || r.Tier2LOCAfter != len(sourceLines(pass1Body)) || f.verifies != 2 {
			t.Fatal("protected public declaration drift not rejected before pass 2 verify", r, f.verifies)
		}
		f.assertGeneration(t, pass1Body, r)
		entries, err := VerifyRunLedger(f.Dir, f.auth.Policy, f.P.RunID)
		must(t, err)
		if entries[len(entries)-1].Event != "simplify_rollback" {
			t.Fatal("missing signed rollback for protected declaration drift", entries[len(entries)-1])
		}
	})
}

func TestSimplifyPass2DeclarationOnlyGain(t *testing.T) {
	f := newPolish(t, 600, true)
	pass1 := bytes.Replace(polishSource(10), []byte("end Solution"), []byte("private theorem unused : True := trivial\nend Solution"), 1)
	pass2 := polishSource(11)
	if len(sourceLines(pass1)) != len(sourceLines(pass2)) {
		t.Fatal("fixture LOC mismatch")
	}
	f.editor(t, pass1, pass2)
	r, err := f.run(t)
	must(t, err)
	beforeMetrics := paper.AnalyzeSolutionBytes([]byte(simplifyChallenge), map[string][]byte{simplifyFile: pass1})
	afterMetrics := paper.AnalyzeSolutionBytes([]byte(simplifyChallenge), map[string][]byte{simplifyFile: pass2})
	if beforeMetrics.SolutionLOC != afterMetrics.SolutionLOC || beforeMetrics.SolutionDeclCount <= afterMetrics.SolutionDeclCount {
		t.Fatal("not a declaration-only fixture", beforeMetrics, afterMetrics)
	}
	if r.Outcome != "promoted" || r.Tier2Passes != 2 || r.Tier2LOCAfter != len(sourceLines(pass2)) || r.Tier2LOCAfter != len(sourceLines(pass1)) || r.DeclsAfter != r.DeclsBefore || !slices.Equal(r.FindingsApplied, []string{"p1-f1", "p2-f1"}) {
		t.Fatal("declaration-only pass 2 gain lost", r)
	}
	if f.verifies != 3 {
		t.Fatal("expected tier1, pass 1 and pass 2 verification", f.verifies)
	}
	f.assertGeneration(t, pass2, r)
}

func TestSimplifyProtectedPublicDecls(t *testing.T) {
	base := `import Challenge
namespace Solution
theorem square : Example.square := fun _ => rfl
def helper := (1 : Nat)
structure Pair where
  x : Nat
  y : Nat
protected theorem guard : True := trivial
end Solution
`
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	for _, tc := range []struct {
		name, after string
		valid       bool
	}{
		{"inferred def body mutation", strings.Replace(base, "def helper := (1 : Nat)", "def helper := true", 1), false},
		{"structure field mutation", strings.Replace(base, "  y : Nat", "  y : Int", 1), false},
		{"public def deletion", strings.Replace(base, "def helper := (1 : Nat)\n", "", 1), false},
		{"public helper extraction", strings.Replace(base, "theorem square : Example.square := fun _ => rfl", "def extracted : Nat := helper\ntheorem square : Example.square := fun _ => rfl", 1), false},
		{"signature mutation", strings.Replace(base, "theorem square : Example.square := fun _ => rfl", "theorem square : ∀ x : Nat, x = x := fun _ => rfl", 1), false},
		{"protected visibility mutation", strings.Replace(base, "protected theorem guard : True := trivial", "theorem guard : True := trivial", 1), false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			err := antiGolf(module(base), module(tc.after), simplifyTarget, []string{"f"}, nil)
			if (err == nil) != tc.valid {
				t.Fatalf("valid=%v err=%v", tc.valid, err)
			}
		})
	}
	left, err := protectedPublicDecls(module(base))
	must(t, err)
	right, err := protectedPublicDecls(module(strings.Replace(base, "def helper := (1 : Nat)", "def helper  :=  /- keep -/ (1 : Nat)", 1)))
	must(t, err)
	if !maps.Equal(left, right) {
		t.Fatal("comment or whitespace inside public declaration changed its fingerprint")
	}
	before := `import Challenge
namespace Solution
private lemma via : Example.square := fun _ => rfl
private lemma aux : Example.square := via
theorem square : Example.square := aux
end Solution
`
	after := `import Challenge
namespace Solution
private lemma aux : Example.square := fun _ => rfl
theorem square : Example.square := aux
end Solution
`
	if err := antiGolf(module(before), module(after), simplifyTarget, []string{"f"}, nil); err != nil {
		t.Fatalf("private folding rejected: %v", err)
	}
	factored := `import Challenge
namespace Solution
private lemma shared : Example.square := fun _ => rfl
private lemma aux : Example.square := shared
theorem square : Example.square := aux
end Solution
`
	if err := antiGolf(module(before), module(factored), simplifyTarget, []string{"f"}, nil); err != nil {
		t.Fatalf("private factoring rejected: %v", err)
	}
}

func TestSimplifyEscapedIdentifierUTF8Fingerprint(t *testing.T) {
	const base = `import Challenge
namespace Solution
def helper := fun («x--tag» : Nat) => 1
theorem square : Example.square := by
  have h : True := True.intro
  exact fun _ => rfl
end Solution
`
	const reducedOK = `import Challenge
namespace Solution
def helper := fun («x--tag» : Nat) => 1
theorem square : Example.square := by
  exact fun _ => rfl
end Solution
`
	mutated := strings.Replace(base, "fun («x--tag» : Nat) => 1", "fun («x--tag» : Nat) => true", 1)
	reducedMutated := strings.Replace(mutated, "  have h : True := True.intro\n", "", 1)
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	if err := antiGolf(module(base), module(reducedOK), simplifyTarget, []string{"f"}, nil); err != nil {
		t.Fatalf("valid proof reduction rejected: %v", err)
	}
	if err := antiGolf(module(base), module(reducedMutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("mutated escaped identifier accepted alongside proof reduction")
	}
	beforeProtected, err := protectedPublicDecls(module(base))
	must(t, err)
	afterProtected, err := protectedPublicDecls(module(mutated))
	must(t, err)
	if maps.Equal(beforeProtected, afterProtected) {
		t.Fatal("escaped identifier mutation did not change protected fingerprints")
	}
	for _, record := range beforeProtected {
		if record.InterfaceFingerprint == "" {
			t.Fatal("empty protected fingerprint")
		}
	}
}

func TestSimplifyWholeFileCommentStripping(t *testing.T) {
	const comment = "/- explanatory text\n-- -/ "
	const before = `import Challenge
namespace Solution
` + comment + `def helper := (1 : Nat)
theorem square : Example.square := by
  have h : True := True.intro
  exact fun _ => rfl
end Solution
`
	mutated := strings.Replace(before, "def helper := (1 : Nat)", "def helper := true", 1)
	reducedMutated := strings.Replace(mutated, "  have h : True := True.intro\n", "", 1)
	reducedOK := strings.Replace(before, "  have h : True := True.intro\n", "", 1)
	reformattedComment := "/- reformatted\n   multiline explanation\n-- still comment -/ "
	commentOnly := strings.Replace(before, comment, reformattedComment, 1)
	reformattedReduced := strings.Replace(reducedOK, comment, reformattedComment, 1)
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	if err := antiGolf(module(before), module(reducedMutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("mutated declaration after multiline block comment accepted")
	}
	beforeProtected, err := protectedPublicDecls(module(before))
	must(t, err)
	afterProtected, err := protectedPublicDecls(module(mutated))
	must(t, err)
	if maps.Equal(beforeProtected, afterProtected) {
		t.Fatal("multiline-comment declaration mutation did not change fingerprints")
	}
	for _, record := range beforeProtected {
		if record.InterfaceFingerprint == "" {
			t.Fatal("empty protected fingerprint")
		}
	}
	commentProtected, err := protectedPublicDecls(module(commentOnly))
	must(t, err)
	if !maps.Equal(beforeProtected, commentProtected) {
		t.Fatal("reformatting a preceding comment changed declaration fingerprints")
	}
	if err := antiGolf(module(before), module(reformattedReduced), simplifyTarget, []string{"f"}, nil); err != nil {
		t.Fatalf("valid proof reduction with reformatted comment rejected: %v", err)
	}
}

func TestSimplifyTypeLevelLetInTheoremSignature(t *testing.T) {
	const before = `import Challenge
namespace Solution
theorem helper : let n : Nat := 1; n = 1 := by rfl
theorem square : Example.square := fun _ => rfl
end Solution
`
	mutated := strings.Replace(before, "let n : Nat := 1; n = 1", "let n : Nat := 1; True", 1)
	bodyOnly := strings.Replace(before, ":= by rfl", ":= by exact rfl", 1)
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	if err := antiGolf(module(before), module(mutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("type-level let signature mutation accepted")
	}
	beforeProtected, err := protectedPublicDecls(module(before))
	must(t, err)
	afterProtected, err := protectedPublicDecls(module(mutated))
	must(t, err)
	if maps.Equal(beforeProtected, afterProtected) {
		t.Fatal("type-level let mutation did not change protected header fingerprint")
	}
	bodyProtected, err := protectedPublicDecls(module(bodyOnly))
	must(t, err)
	if maps.Equal(beforeProtected, bodyProtected) {
		t.Fatal("unparenthesized type-level let did not fail closed on proof-body change")
	}
	if err := antiGolf(module(before), module(bodyOnly), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("unparenthesized let type allowed proof-body-only simplification")
	}
}

func TestSimplifyEffectivePublicTypesAndContext(t *testing.T) {
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	const privateData = `import Challenge
namespace Solution
private def seed := (1 : Nat)
def exported := seed
theorem square : Example.square := fun _ => rfl
end Solution
`
	mutatedSeed := strings.Replace(privateData, "private def seed := (1 : Nat)", "private def seed := true", 1)
	if err := antiGolf(module(privateData), module(mutatedSeed), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("transitive private data mutation accepted")
	}
	beforeProtected, err := protectedPublicDecls(module(privateData))
	must(t, err)
	afterProtected, err := protectedPublicDecls(module(mutatedSeed))
	must(t, err)
	if maps.Equal(beforeProtected, afterProtected) {
		t.Fatal("transitive private data dependency not protected")
	}
	foundPrivateDef := false
	for _, record := range beforeProtected {
		if record.Visibility == "private" && record.Kind == "def" {
			foundPrivateDef = true
			if record.InterfaceFingerprint == "" {
				t.Fatal("empty private data fingerprint")
			}
		}
	}
	if !foundPrivateDef {
		t.Fatal("referenced private data declaration absent from protected set")
	}
	const contextFile = `import Challenge
namespace Solution
variable (x : Nat)
def exported := x
theorem square : Example.square := fun _ => rfl
end Solution
`
	mutatedContext := strings.Replace(contextFile, "variable (x : Nat)", "variable (x : Bool)", 1)
	if err := antiGolf(module(contextFile), module(mutatedContext), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("file context directive mutation accepted")
	}
	beforeContext, err := contextDirectives(module(contextFile))
	must(t, err)
	afterContext, err := contextDirectives(module(mutatedContext))
	must(t, err)
	if maps.EqualFunc(beforeContext, afterContext, slices.Equal) {
		t.Fatal("variable context directive mutation did not change context sequence")
	}
}

func TestSimplifyTypeLevelHaveAndMatchInTheoremSignature(t *testing.T) {
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	const haveBase = `import Challenge
namespace Solution
theorem helper : have h : True := trivial; True := by trivial
theorem square : Example.square := fun _ => rfl
end Solution
`
	haveMutated := strings.Replace(haveBase, "have h : True := trivial; True := by trivial", "have h : True := trivial; 0 = 0 := by rfl", 1)
	haveBodyOnly := strings.Replace(haveBase, ":= by trivial", ":= by exact trivial", 1)
	if err := antiGolf(module(haveBase), module(haveMutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("type-level have header mutation accepted")
	}
	if err := antiGolf(module(haveBase), module(haveBodyOnly), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("unparenthesized type-level have allowed proof-body-only simplification")
	}
	haveBefore, err := protectedPublicDecls(module(haveBase))
	must(t, err)
	haveAfter, err := protectedPublicDecls(module(haveMutated))
	must(t, err)
	if maps.Equal(haveBefore, haveAfter) {
		t.Fatal("type-level have header mutation did not change protected fingerprints")
	}
	haveBodyProtected, err := protectedPublicDecls(module(haveBodyOnly))
	must(t, err)
	if maps.Equal(haveBefore, haveBodyProtected) {
		t.Fatal("unparenthesized type-level have did not fail closed on proof-body change")
	}

	const matchBase = `import Challenge
namespace Solution
theorem helper : match true with | true => True | false => True := by trivial
theorem square : Example.square := fun _ => rfl
end Solution
`
	matchMutated := strings.Replace(matchBase, "| false => True := by trivial", "| false => 0 = 0 := by rfl", 1)
	matchBodyOnly := strings.Replace(matchBase, ":= by trivial", ":= by exact trivial", 1)
	if err := antiGolf(module(matchBase), module(matchMutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("type-level match header mutation accepted")
	}
	if err := antiGolf(module(matchBase), module(matchBodyOnly), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("unparenthesized type-level match allowed proof-body-only simplification")
	}
	matchBefore, err := protectedPublicDecls(module(matchBase))
	must(t, err)
	matchAfter, err := protectedPublicDecls(module(matchMutated))
	must(t, err)
	if maps.Equal(matchBefore, matchAfter) {
		t.Fatal("type-level match header mutation did not change protected fingerprints")
	}
	matchBodyProtected, err := protectedPublicDecls(module(matchBodyOnly))
	must(t, err)
	if maps.Equal(matchBefore, matchBodyProtected) {
		t.Fatal("unparenthesized type-level match did not fail closed on proof-body change")
	}
}

func TestSimplifyDottedProjectionPrivateDependency(t *testing.T) {
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	const direct = `import Challenge
namespace Solution
private def pair := ((0 : Nat), (0 : Nat))
theorem helper : pair.fst = pair.fst := rfl
theorem square : Example.square := fun _ => rfl
end Solution
`
	directMutated := strings.Replace(direct, "private def pair := ((0 : Nat), (0 : Nat))", "private def pair := (false, (0 : Nat))", 1)
	if err := antiGolf(module(direct), module(directMutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("direct projection private dependency mutation accepted")
	}
	before, err := protectedPublicDecls(module(direct))
	must(t, err)
	after, err := protectedPublicDecls(module(directMutated))
	must(t, err)
	if maps.Equal(before, after) {
		t.Fatal("dotted projection did not protect private dependency")
	}
	if _, ok := before[simplifyFile+"\x00Solution.pair"]; !ok {
		t.Fatal("direct projection did not protect private pair")
	}

	const escaped = `import Challenge
namespace Solution
private def pair := ((0 : Nat), (0 : Nat))
theorem helper : «pair».fst = «pair».fst := rfl
theorem square : Example.square := fun _ => rfl
end Solution
`
	escapedMutated := strings.Replace(escaped, "private def pair := ((0 : Nat), (0 : Nat))", "private def pair := (false, (0 : Nat))", 1)
	if err := antiGolf(module(escaped), module(escapedMutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("escaped projection private dependency mutation accepted")
	}
	escapedBefore, err := protectedPublicDecls(module(escaped))
	must(t, err)
	escapedAfter, err := protectedPublicDecls(module(escapedMutated))
	must(t, err)
	if maps.Equal(escapedBefore, escapedAfter) {
		t.Fatal("escaped projection did not protect private dependency")
	}
	if _, ok := escapedBefore[simplifyFile+"\x00Solution.pair"]; !ok {
		t.Fatal("escaped projection did not protect pair")
	}

	const qualified = `import Challenge
namespace Solution
private def pair := ((0 : Nat), (0 : Nat))
theorem helper : Solution.«pair».fst = Solution.«pair».fst := rfl
theorem square : Example.square := fun _ => rfl
end Solution
`
	qualifiedMutated := strings.Replace(qualified, "private def pair := ((0 : Nat), (0 : Nat))", "private def pair := (false, (0 : Nat))", 1)
	if err := antiGolf(module(qualified), module(qualifiedMutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("namespace-qualified escaped projection mutation accepted")
	}
	qualifiedBefore, err := protectedPublicDecls(module(qualified))
	must(t, err)
	qualifiedAfter, err := protectedPublicDecls(module(qualifiedMutated))
	must(t, err)
	if maps.Equal(qualifiedBefore, qualifiedAfter) {
		t.Fatal("namespace-qualified escaped projection did not protect private dependency")
	}
	if _, ok := qualifiedBefore[simplifyFile+"\x00Solution.pair"]; !ok {
		t.Fatal("namespace-qualified escaped projection did not protect pair")
	}

	const chain = `import Challenge
namespace Solution
private def leaf := (0 : Nat)
private def wrap := (leaf, leaf)
theorem helper : wrap.fst = wrap.fst := rfl
theorem square : Example.square := fun _ => rfl
end Solution
`
	chainMutated := strings.Replace(chain, "private def leaf := (0 : Nat)", "private def leaf := false", 1)
	if err := antiGolf(module(chain), module(chainMutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("transitive projection private dependency mutation accepted")
	}
	chainBefore, err := protectedPublicDecls(module(chain))
	must(t, err)
	for _, name := range []string{"Solution.leaf", "Solution.wrap"} {
		if _, ok := chainBefore[simplifyFile+"\x00"+name]; !ok {
			t.Fatalf("transitive projection did not protect %s", name)
		}
	}

	const reductionBefore = `import Challenge
namespace Solution
private def pair := ((0 : Nat), (0 : Nat))
theorem helper : pair.fst = pair.fst := by
  have h : pair.fst = pair.fst := rfl
  exact h
theorem square : Example.square := fun _ => rfl
end Solution
`
	reductionAfter := strings.Replace(reductionBefore, "theorem helper : pair.fst = pair.fst := by\n  have h : pair.fst = pair.fst := rfl\n  exact h", "theorem helper : pair.fst = pair.fst := rfl", 1)
	if err := antiGolf(module(reductionBefore), module(reductionAfter), simplifyTarget, []string{"f"}, nil); err != nil {
		t.Fatalf("legitimate proof-body reduction with unchanged interface rejected: %v", err)
	}
}

func TestSimplifyRootQualifiedPrivateDependency(t *testing.T) {
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	const base = `import Challenge
namespace Solution
private abbrev Input := Nat
theorem helper (x : _root_.Solution.Input) : x = x := by
  have h : x = x := rfl
  exact h
theorem square : Example.square := fun _ => rfl
end Solution
`
	mutated := strings.Replace(base, "private abbrev Input := Nat", "private abbrev Input := Bool", 1)
	reduced := strings.Replace(base, "theorem helper (x : _root_.Solution.Input) : x = x := by\n  have h : x = x := rfl\n  exact h", "theorem helper (x : _root_.Solution.Input) : x = x := rfl", 1)
	combined := strings.Replace(mutated, "theorem helper (x : _root_.Solution.Input) : x = x := by\n  have h : x = x := rfl\n  exact h", "theorem helper (x : _root_.Solution.Input) : x = x := rfl", 1)
	before, err := protectedPublicDecls(module(base))
	must(t, err)
	key := simplifyFile + "\x00Solution.Input"
	if _, ok := before[key]; !ok {
		t.Fatal("_root_ qualified reference did not protect private Solution.Input")
	}
	after, err := protectedPublicDecls(module(mutated))
	must(t, err)
	if maps.Equal(before, after) {
		t.Fatal("_root_ private dependency mutation did not change protected set")
	}
	if err := antiGolf(module(base), module(mutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("_root_ qualified private dependency mutation accepted")
	}
	if err := antiGolf(module(base), module(reduced), simplifyTarget, []string{"f"}, nil); err != nil {
		t.Fatalf("unchanged-interface proof reduction rejected: %v", err)
	}
	if err := antiGolf(module(base), module(combined), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("_root_ private dependency mutation accepted alongside proof reduction")
	}
}

func TestSimplifyInterpolatedStringPrivateDependency(t *testing.T) {
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	const base = `import Challenge
namespace Solution
private def tag := (1 : Nat)
section
variable (x : Fin ((s!"{tag}").length + 1))
theorem helper : x = x := by
  have h : x = x := rfl
  exact h
end
theorem square : Example.square := fun _ => rfl
end Solution
`
	mutated := strings.Replace(base, "private def tag := (1 : Nat)", "private def tag := (10 : Nat)", 1)
	reduced := strings.Replace(base, "theorem helper : x = x := by\n  have h : x = x := rfl\n  exact h", "theorem helper : x = x := rfl", 1)
	combined := strings.Replace(mutated, "theorem helper : x = x := by\n  have h : x = x := rfl\n  exact h", "theorem helper : x = x := rfl", 1)
	before, err := protectedPublicDecls(module(base))
	must(t, err)
	key := simplifyFile + "\x00Solution.tag"
	if _, ok := before[key]; !ok {
		t.Fatal("interpolated string reference did not protect private Solution.tag")
	}
	after, err := protectedPublicDecls(module(mutated))
	must(t, err)
	if maps.Equal(before, after) {
		t.Fatal("interpolated string dependency mutation did not change protected set")
	}
	if err := antiGolf(module(base), module(mutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("interpolated string private dependency mutation accepted")
	}
	if err := antiGolf(module(base), module(reduced), simplifyTarget, []string{"f"}, nil); err != nil {
		t.Fatalf("unchanged-interface proof reduction rejected: %v", err)
	}
	if err := antiGolf(module(base), module(combined), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("interpolated string private dependency mutation accepted alongside proof reduction")
	}
	const escaped = `import Challenge
namespace Solution
private def tag := (1 : Nat)
section
variable (x : Fin ((s!"{(fun («}» : Nat) => tag + «}») 0}").length + 1))
theorem helper : x = x := by
  have h : x = x := rfl
  exact h
end
theorem square : Example.square := fun _ => rfl
end Solution
`
	escapedMutated := strings.Replace(escaped, "private def tag := (1 : Nat)", "private def tag := (10 : Nat)", 1)
	escapedCombined := strings.Replace(escapedMutated, "theorem helper : x = x := by\n  have h : x = x := rfl\n  exact h", "theorem helper : x = x := rfl", 1)
	escapedBefore, err := protectedPublicDecls(module(escaped))
	must(t, err)
	if _, ok := escapedBefore[key]; !ok {
		t.Fatal("escaped-projection interpolated string reference did not protect private Solution.tag")
	}
	if err := antiGolf(module(escaped), module(escapedCombined), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("escaped-projection interpolated string private dependency mutation accepted alongside proof reduction")
	}
}

func TestSimplifyCanonicalEscapedIdentifierComponents(t *testing.T) {
	cases := []struct {
		ident string
		want  []string
	}{
		{"«a.b».c", []string{"a.b", "c"}},
		{"«pair».fst", []string{"pair", "fst"}},
		{"Foo.«pair».fst", []string{"Foo", "pair", "fst"}},
		{"_root_.Solution.Input", []string{"Solution", "Input"}},
		{"_root_.«Solution».«Input»", []string{"Solution", "Input"}},
	}
	for _, tc := range cases {
		if got := canonicalIdentComponents(tc.ident); !slices.Equal(got, tc.want) {
			t.Fatalf("canonicalIdentComponents(%q) = %v, want %v", tc.ident, got, tc.want)
		}
	}
	trueCases := []struct {
		tokens map[string]bool
		name   string
	}{
		{map[string]bool{"«pair».fst": true}, "pair"},
		{map[string]bool{"«pair».fst": true}, "Solution.pair"},
		{map[string]bool{"_root_.Solution.Input": true}, "Solution.Input"},
	}
	for _, tc := range trueCases {
		if !tokenReferencesName(tc.tokens, tc.name) {
			t.Fatalf("token %v did not reference %q", tc.tokens, tc.name)
		}
	}
	if tokenReferencesName(map[string]bool{"«a.b».c": true}, "a") {
		t.Fatal("escaped dotted component falsely matched a prefix name")
	}
}

func TestSimplifyPrivateTheoremInProtectedInterface(t *testing.T) {
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	const base = `import Challenge
namespace Solution
private theorem witness : True := trivial
def exported := witness
theorem square : Example.square := fun _ => rfl
end Solution
`
	mutated := strings.Replace(base, "private theorem witness : True := trivial", "private theorem witness : 0 = 0 := rfl", 1)
	if err := antiGolf(module(base), module(mutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("private theorem header mutation in protected interface accepted")
	}
	before, err := protectedPublicDecls(module(base))
	must(t, err)
	after, err := protectedPublicDecls(module(mutated))
	must(t, err)
	if maps.Equal(before, after) {
		t.Fatal("private theorem in public def interface was not protected")
	}

	const proofA = `import Challenge
namespace Solution
private theorem witness : True := by trivial
def exported := witness
theorem square : Example.square := fun _ => rfl
end Solution
`
	proofB := strings.Replace(proofA, ":= by trivial", ":= by exact trivial", 1)
	if err := antiGolf(module(proofA), module(proofB), simplifyTarget, []string{"f"}, nil); err != nil {
		t.Fatalf("private theorem proof-body-only change rejected: %v", err)
	}
	protectedA, err := protectedPublicDecls(module(proofA))
	must(t, err)
	protectedB, err := protectedPublicDecls(module(proofB))
	must(t, err)
	if !maps.Equal(protectedA, protectedB) {
		t.Fatal("private theorem proof body altered protected fingerprint")
	}
}

func TestSimplifyActiveContextPerProtectedDeclaration(t *testing.T) {
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	const sectionsBefore = `import Challenge
namespace Solution
section
variable (x : Nat)
def exported := x
end
section
variable (x : Bool)
theorem square : Example.square := fun _ => rfl
end
end Solution
`
	const sectionsAfter = `import Challenge
namespace Solution
section
variable (x : Nat)
end
section
variable (x : Bool)
def exported := x
theorem square : Example.square := fun _ => rfl
end
end Solution
`
	if err := antiGolf(module(sectionsBefore), module(sectionsAfter), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("declaration moved across variable section boundary accepted")
	}
	before, err := protectedPublicDecls(module(sectionsBefore))
	must(t, err)
	after, err := protectedPublicDecls(module(sectionsAfter))
	must(t, err)
	if maps.Equal(before, after) {
		t.Fatal("section context change did not alter protected declaration record")
	}

	const openBefore = `import Challenge
namespace Solution
open Nat
def exported := (1 : Nat)
theorem square : Example.square := fun _ => rfl
end Solution
`
	const openAfter = `import Challenge
namespace Solution
def exported := (1 : Nat)
open Nat
theorem square : Example.square := fun _ => rfl
end Solution
`
	if err := antiGolf(module(openBefore), module(openAfter), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("declaration moved across open boundary accepted")
	}

	const includeBefore = `import Challenge
namespace Solution
variable (x : Nat)
include x
def exported := x
theorem square : Example.square := fun _ => rfl
end Solution
`
	includeRemoved := strings.Replace(includeBefore, "include x\n", "", 1)
	if err := antiGolf(module(includeBefore), module(includeRemoved), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("removing include affecting protected declaration accepted")
	}
	const omitBefore = `import Challenge
namespace Solution
variable (x : Nat)
def exported := x
theorem square : Example.square := fun _ => rfl
end Solution
`
	omitAdded := strings.Replace(omitBefore, "variable (x : Nat)\n", "variable (x : Nat)\nomit x\n", 1)
	if err := antiGolf(module(omitBefore), module(omitAdded), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("adding omit affecting protected declaration accepted")
	}

	const dupOpen = `import Challenge
namespace Solution
open Nat
open Nat
def exported := (1 : Nat)
theorem square : Example.square := fun _ => rfl
end Solution
`
	dedupedOpen := strings.Replace(dupOpen, "open Nat\nopen Nat\n", "open Nat\n", 1)
	if err := antiGolf(module(dupOpen), module(dedupedOpen), simplifyTarget, []string{"f"}, nil); err != nil {
		t.Fatalf("duplicate open pruning rejected: %v", err)
	}
	dedupContext, err := contextDirectives(module(dedupedOpen))
	must(t, err)
	dupContext, err := contextDirectives(module(dupOpen))
	must(t, err)
	if !maps.EqualFunc(dupContext, dedupContext, slices.Equal) {
		t.Fatal("duplicate open changed context directive sequence")
	}
}

func TestSimplifyMultibyteCharLiteralNormalization(t *testing.T) {
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	const lambdaFile = `import Challenge
namespace Solution
def marker := 'λ'
def text := "-- keep //- #'"
theorem square : Example.square := fun _ => rfl
end Solution
`
	alphaFile := strings.Replace(lambdaFile, "'λ'", "'α'", 1)
	changedText := strings.Replace(lambdaFile, "\"-- keep //- #'\"", "\"--other//-#'\"", 1)
	before, err := protectedPublicDecls(module(lambdaFile))
	must(t, err)
	after, err := protectedPublicDecls(module(alphaFile))
	must(t, err)
	if maps.Equal(before, after) {
		t.Fatal("multibyte char literal mutation produced identical fingerprints")
	}
	textAfter, err := protectedPublicDecls(module(changedText))
	must(t, err)
	if maps.Equal(before, textAfter) {
		t.Fatal("comment-like content inside literal was altered or collapsed")
	}
	if normalizeLeanSource("def marker := 'λ'") == normalizeLeanSource("def marker := 'α'") {
		t.Fatal("multibyte char literals normalized identically")
	}
	if normalizeLeanSource(`def text := "-- keep //-"`) == normalizeLeanSource(`def text := "--other//-"`) {
		t.Fatal("comment-like literal content was stripped during normalization")
	}
}

func TestSimplifySecondPassUsesTier2EntryLOC(t *testing.T) {
	f := newPolish(t, 544, true)
	f.stages(t, polishSource(494))
	f.editor(t, polishSource(479))
	r, err := f.run(t)
	must(t, err)
	if r.Outcome != "promoted" || !r.AntiGolfPass || r.Tier1LOCBefore != 550 || r.Tier1LOCAfter != 500 || r.Tier2LOCBefore != 500 || r.Tier2LOCAfter != 485 {
		t.Fatal(r)
	}
	if r.Tier2Passes != 1 || !slices.Equal(r.FindingsApplied, []string{"p1-f1"}) || f.verifies != 2 || len(f.turns) != 2 {
		t.Fatal(r, f.verifies, f.turns)
	}
	f.assertGeneration(t, polishSource(479), r)
}

func TestSimplifyClosedWorldTheoremHeaderFailClosed(t *testing.T) {
	module := func(header string) map[string][]byte {
		return map[string][]byte{simplifyFile: []byte("import Challenge\nnamespace Solution\n" + header + "\ntheorem square : Example.square := fun _ => rfl\nend Solution\n")}
	}
	negative := []struct {
		name, before, after string
	}{
		{
			"letI inside match type",
			"theorem helper : match true with | true => letI : Inhabited Nat := ⟨0⟩; True | false => True := by trivial",
			"theorem helper : 0 = 0 := by rfl",
		},
		{
			"fun equation branch",
			"theorem helper : ∃ f : Bool → Nat, f = fun | true => 0 | false => 1 := ⟨_, rfl⟩",
			"theorem helper : ∃ f : Bool → Nat, f = fun | true => 2 | false => 1 := ⟨_, rfl⟩",
		},
		{
			"type-level let",
			"theorem helper : let n : Nat := 1; n = 1 := by rfl",
			"theorem helper : True := by trivial",
		},
		{
			"type-level have",
			"theorem helper : have h : True := trivial; True := by trivial",
			"theorem helper : 0 = 0 := by rfl",
		},
		{
			"standalone letI",
			"theorem helper : letI : Inhabited Nat := ⟨0⟩; True := by trivial",
			"theorem helper : letI : Inhabited Nat := ⟨1⟩; True := by trivial",
		},
		{
			"equation-style theorem without assign",
			"theorem helper : ∀ n : Nat, n = n | 0 => rfl | _ + 1 => rfl",
			"theorem helper : ∀ n : Nat, n = n | 0 => rfl | _ + 1 => by rfl",
		},
		{
			"proof body edit beneath ambiguous header",
			"theorem helper : let n : Nat := 1; n = 1 := by exact rfl",
			"theorem helper : let n : Nat := 1; n = 1 := by rfl",
		},
	}
	for _, tc := range negative {
		t.Run("negative/"+tc.name, func(t *testing.T) {
			before := module(tc.before)
			after := module(tc.after)
			if err := antiGolf(before, after, simplifyTarget, []string{"f"}, nil); err == nil {
				t.Fatal("closed-world header mutation accepted")
			}
			beforeProtected, err := protectedPublicDecls(before)
			must(t, err)
			afterProtected, err := protectedPublicDecls(after)
			must(t, err)
			if maps.Equal(beforeProtected, afterProtected) {
				t.Fatal("closed-world header produced identical fingerprints")
			}
		})
	}
	positive := []struct {
		name, before, after string
	}{
		{
			"ordinary theorem body",
			"theorem helper : True := by exact trivial",
			"theorem helper : True := by trivial",
		},
		{
			"parenthesized let type",
			"theorem helper : (let n : Nat := 1; n = 1) := by exact rfl",
			"theorem helper : (let n : Nat := 1; n = 1) := by rfl",
		},
		{
			"parenthesized have type",
			"theorem helper : (have h : True := trivial; True) := by exact trivial",
			"theorem helper : (have h : True := trivial; True) := by trivial",
		},
		{
			"parenthesized fun type",
			"theorem helper : (∃ f : Bool → Nat, f = (fun | true => 0 | false => 1)) := by exact ⟨_, rfl⟩",
			"theorem helper : (∃ f : Bool → Nat, f = (fun | true => 0 | false => 1)) := ⟨_, rfl⟩",
		},
	}
	for _, tc := range positive {
		t.Run("positive/"+tc.name, func(t *testing.T) {
			before := module(tc.before)
			after := module(tc.after)
			if err := antiGolf(before, after, simplifyTarget, []string{"f"}, nil); err != nil {
				t.Fatalf("allowed proof-body change rejected: %v", err)
			}
			beforeProtected, err := protectedPublicDecls(before)
			must(t, err)
			afterProtected, err := protectedPublicDecls(after)
			must(t, err)
			if !maps.Equal(beforeProtected, afterProtected) {
				t.Fatal("proof-body-only change altered protected fingerprints")
			}
		})
	}
}

func TestSimplifyActiveContextPrivateDependency(t *testing.T) {
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	const base = `import Challenge
namespace Solution
private abbrev Input := Nat
section
variable (x : Input)
theorem helper : x = x := rfl
end
theorem square : Example.square := fun _ => rfl
end Solution
`
	mutated := strings.Replace(base, "private abbrev Input := Nat", "private abbrev Input := Bool", 1)
	if err := antiGolf(module(base), module(mutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("active context private dependency mutation accepted")
	}
	before, err := protectedPublicDecls(module(base))
	must(t, err)
	after, err := protectedPublicDecls(module(mutated))
	must(t, err)
	if _, ok := before[simplifyFile+"\x00Solution.Input"]; !ok {
		t.Fatal("active context did not protect private Input")
	}
	if maps.Equal(before, after) {
		t.Fatal("active context private dependency mutation did not change protected set")
	}
	const withDead = `import Challenge
namespace Solution
private abbrev Input := Nat
section
variable (x : Input)
theorem helper : x = x := rfl
end
private lemma dead : True := trivial
theorem square : Example.square := fun _ => rfl
end Solution
`
	withoutDead := strings.Replace(withDead, "private lemma dead : True := trivial\n", "", 1)
	deadBefore, err := protectedPublicDecls(module(withDead))
	must(t, err)
	if _, ok := deadBefore[simplifyFile+"\x00Solution.dead"]; ok {
		t.Fatal("unused private lemma unexpectedly protected")
	}
	if err := antiGolf(module(withDead), module(withoutDead), simplifyTarget, []string{"f"}, nil); err != nil {
		t.Fatalf("removing unused private lemma rejected: %v", err)
	}
}

func TestSimplifyCommandLocalInContextScope(t *testing.T) {
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	t.Run("open Nat in antiGolf", func(t *testing.T) {
		const base = `import Challenge
namespace Solution
section
variable (x : Nat)
open Nat in
private theorem dead : True := trivial
theorem helper : True := trivial
theorem square : Example.square := fun _ => rfl
end
end Solution
`
		removed := strings.Replace(base, "private theorem dead : True := trivial\n", "", 1)
		if err := antiGolf(module(base), module(removed), simplifyTarget, []string{"f"}, nil); err == nil {
			t.Fatal("command-local open in shifting onto next declaration accepted")
		}
		before, err := protectedPublicDecls(module(base))
		must(t, err)
		after, err := protectedPublicDecls(module(removed))
		must(t, err)
		key := simplifyFile + "\x00Solution.helper"
		if before[key] == after[key] {
			t.Fatal("command-local open in shift did not alter helper protected context")
		}
	})
	for _, directive := range []string{"include x in", "omit x in"} {
		t.Run(directive, func(t *testing.T) {
			base := "import Challenge\nsection\nvariable (x : Nat)\n" + directive +
				"\nprivate theorem dead : True := trivial\ntheorem helper : True := trivial\nend\n"
			removed := strings.Replace(base, "private theorem dead : True := trivial\n", "", 1)
			keyword := strings.Fields(directive)[0]
			snapshot := func(body string, dead bool, helperLine int) (activeContextSnapshot, activeContextSnapshot) {
				files := module(body)
				idx := newSourceIndex(files)
				sf, err := idx.file(simplifyFile)
				must(t, err)
				var decls []paper.LeanDecl
				if dead {
					decls = append(decls, paper.LeanDecl{Name: "dead", Kind: "theorem", Visibility: "private", File: simplifyFile, LineStart: 5, LineEnd: 5})
				}
				decls = append(decls, paper.LeanDecl{Name: "helper", Kind: "theorem", Visibility: "public", File: simplifyFile, LineStart: helperLine, LineEnd: helperLine})
				snaps, err := declarationActiveContextSnapshots(files, decls, idx)
				must(t, err)
				cmds, err := scanTopLevelCommands(sf, decls)
				must(t, err)
				foundLocal := false
				for _, cmd := range cmds {
					if cmd.keyword == keyword && cmd.localIn {
						foundLocal = true
					}
				}
				if !foundLocal {
					t.Fatalf("scanTopLevelCommands did not mark %q localIn", directive)
				}
				return snaps[simplifyFile+"\x00dead"], snaps[simplifyFile+"\x00helper"]
			}
			deadBefore, helperBefore := snapshot(base, true, 6)
			_, helperAfter := snapshot(removed, false, 5)
			if !strings.Contains(deadBefore.Fingerprint, directive) {
				t.Fatalf("private dead did not receive command-local directive: %+v", deadBefore)
			}
			if strings.Contains(helperBefore.Fingerprint, directive) {
				t.Fatalf("command-local directive leaked past private dead: %+v", helperBefore)
			}
			if !strings.Contains(helperAfter.Fingerprint, directive) {
				t.Fatalf("command-local directive did not shift onto helper after removal: %+v", helperAfter)
			}
			if helperBefore.Fingerprint == helperAfter.Fingerprint {
				t.Fatal("command-local in shift did not alter helper protected context")
			}
		})
	}
	t.Run("governed open is not deduplicated", func(t *testing.T) {
		const base = `import Challenge
namespace Solution
section
variable (x : Nat)
open Nat
include x in
open Nat
theorem helper : True := trivial
end
theorem square : Example.square := fun _ => rfl
end Solution
`
		removed := strings.Replace(base, "include x in\nopen Nat\n", "include x in\n", 1)
		before, err := protectedPublicDecls(module(base))
		must(t, err)
		after, err := protectedPublicDecls(module(removed))
		must(t, err)
		key := simplifyFile + "\x00Solution.helper"
		if strings.Contains(before[key].ActiveContextFingerprint, "include x in") {
			t.Fatalf("helperBefore.ActiveContextFingerprint unexpectedly contains include x in: %+v", before[key])
		}
		if !strings.Contains(after[key].ActiveContextFingerprint, "include x in") {
			t.Fatalf("helperAfter.ActiveContextFingerprint does not contain include x in: %+v", after[key])
		}
		if before[key].ActiveContextFingerprint == after[key].ActiveContextFingerprint {
			t.Fatalf("removing governed open Nat did not change helper active context: %+v %+v", before[key], after[key])
		}
		beforeDir, err := contextDirectives(module(base))
		must(t, err)
		count := 0
		for _, item := range beforeDir[simplifyFile] {
			if item == "open Nat" {
				count++
			}
		}
		if count != 2 {
			t.Fatalf("open governed by include ... in was deduplicated: %v", beforeDir)
		}
		if err := antiGolf(module(base), module(removed), simplifyTarget, []string{"f"}, nil); err == nil {
			t.Fatal("removing open governed by include ... in accepted")
		}
	})
	for _, directive := range []string{"include x in", "omit x in"} {
		t.Run("real declarations/"+directive, func(t *testing.T) {
			base := `import Challenge
namespace Solution
section
variable (x : Nat)
` + directive + `
private theorem dead : True := trivial
theorem helper : True := trivial
end
theorem square : Example.square := fun _ => rfl
end Solution
`
			removed := strings.Replace(base, "private theorem dead : True := trivial\n", "", 1)
			decls, err := solutionDeclarations(module(base))
			must(t, err)
			foundDead, foundHelper := false, false
			for _, d := range decls {
				if strings.HasSuffix(d.Name, ".dead") || d.Name == "dead" {
					foundDead = true
				}
				if strings.HasSuffix(d.Name, ".helper") || d.Name == "helper" {
					foundHelper = true
				}
			}
			if !foundDead || !foundHelper {
				t.Fatalf("real declarations missing: %+v", decls)
			}
			before, err := protectedPublicDecls(module(base))
			must(t, err)
			after, err := protectedPublicDecls(module(removed))
			must(t, err)
			key := simplifyFile + "\x00Solution.helper"
			if before[key].ActiveContextFingerprint == after[key].ActiveContextFingerprint {
				t.Fatal("command-local directive shift did not alter helper protected context")
			}
			if err := antiGolf(module(base), module(removed), simplifyTarget, []string{"f"}, nil); err == nil {
				t.Fatal("removing private helper under command-local directive accepted")
			}
		})
	}
	t.Run("distinct open in commands", func(t *testing.T) {
		const base = `import Challenge
namespace Solution
open Nat in
private theorem dead : True := trivial
open Nat in
theorem helper : True := trivial
theorem square : Example.square := fun _ => rfl
end Solution
`
		removed := strings.Replace(base, "open Nat in\ntheorem helper", "theorem helper", 1)
		beforeDir, err := contextDirectives(module(base))
		must(t, err)
		count := 0
		for _, item := range beforeDir[simplifyFile] {
			if item == "open Nat in" {
				count++
			}
		}
		if count != 2 {
			t.Fatalf("distinct open in directives collapsed: %v", beforeDir)
		}
		if err := antiGolf(module(base), module(removed), simplifyTarget, []string{"f"}, nil); err == nil {
			t.Fatal("removing command-local open in governing public helper accepted")
		}
	})
}

func TestSimplifyCommandLocalIncludeInlineDeclaration(t *testing.T) {
	module := func(body string) map[string][]byte { return map[string][]byte{simplifyFile: []byte(body)} }
	const base = `import Challenge
namespace Solution
private abbrev Input := Nat
section
variable (x : Nat)
include x in theorem helper (y : Input) : y = y := rfl
end
theorem square : Example.square := fun _ => rfl
end Solution
`
	mutated := strings.Replace(base, "private abbrev Input := Nat", "private abbrev Input := Bool", 1)
	before, err := protectedPublicDecls(module(base))
	must(t, err)
	for _, name := range []string{"Solution.helper", "Solution.Input"} {
		if _, ok := before[simplifyFile+"\x00"+name]; !ok {
			t.Fatalf("inline include declaration did not protect %s: %+v", name, before)
		}
	}
	if err := antiGolf(module(base), module(mutated), simplifyTarget, []string{"f"}, nil); err == nil {
		t.Fatal("inline include private dependency mutation accepted")
	}
}

func TestSimplifyLeanCharLiteralScanning(t *testing.T) {
	for _, literal := range []string{`'λ'`, `'\''`, `'\u03bb'`} {
		if got := leanCharEnd(literal, 0); got != len(literal) {
			t.Fatalf("leanCharEnd(%q, 0) = %d, want %d", literal, got, len(literal))
		}
		tokens := scanLeanTokens(literal)
		if len(tokens) != 1 || tokens[0].kind != leanTokenLiteral || tokens[0].start != 0 || tokens[0].end != len(literal) || tokens[0].text != literal {
			t.Fatalf("scanLeanTokens(%q) = %+v", literal, tokens)
		}
	}
}
