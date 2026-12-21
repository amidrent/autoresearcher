package pipeline

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

func testNode(id, statement string) proof.BlueprintNode {
	ref := proof.StatementRef{NodeID: id, NodeRevision: 1, LeanStatementSHA256: digest([]byte(statement))}
	return proof.BlueprintNode{NodeID: id, NodeRevision: 1, Depth: 1, ParentNodeID: "target", Critical: true, LeanStatement: statement, TacticFamily: "simp", FalsifySpec: proof.SubLemmaCheckSpec{SchemaVersion: proof.SubLemmaCheckSchema, StatementRef: ref, LeanStatement: statement, Kind: "auto"}}
}
func testBranch(id string, nodes ...proof.BlueprintNode) proof.BlueprintBranch {
	return proof.BlueprintBranch{BranchID: id, StrategySummary: "Use arithmetic", Nodes: nodes}
}
func testPlan(mode string, branches ...proof.BlueprintBranch) proof.BlueprintPlan {
	return proof.BlueprintPlan{SchemaVersion: proof.BlueprintPlanSchema, Mode: mode, Branches: branches, QueryDispositions: []proof.QueryDisposition{}}
}

func criticPASSReply(context.Context, runnerRequest) ([]byte, error) {
	return []byte(`{"findings":[],"verdict":"PASS"}`), nil
}
func testChildren(parent string, depth int, ids ...string) []proof.BlueprintNode {
	var children []proof.BlueprintNode
	for _, id := range ids {
		n := testNode(id, "1 = 1")
		n.Depth, n.ParentNodeID = depth, parent
		children = append(children, n)
	}
	return children
}

func fixtureScreen(_ context.Context, o proof.HelperScreenOptions) (proof.ScreenedSolution, error) {
	root := filepath.Join(o.RunRoot, branchDir(o.BranchID))
	pin, err := proof.PinDir(root)
	if err != nil {
		return proof.ScreenedSolution{}, err
	}
	defer pin.Close()
	out := proof.ScreenedSolution{Files: map[string][]byte{}}
	err = fs.WalkDir(os.DirFS(root), "Solution", func(name string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		data, err := pin.ReadFile(name, maxSource)
		if err != nil {
			return err
		}
		if _, bad := verifier.ScanStaticForbidden(string(data)); len(bad) > 0 {
			return proof.ErrInvalid
		}
		out.Files[name] = data
		return nil
	})
	return out, err
}

func fixtureCheck(_ context.Context, root, branch string, s proof.SubLemmaCheckSpec, authority ...proof.Authority) (proof.SubLemmaScreenRecord, error) {
	ir, err := proof.TranslateSubLemma(s)
	if err != nil {
		return proof.SubLemmaScreenRecord{}, err
	}
	r := proof.SubLemmaScreenRecord{SchemaVersion: proof.SubLemmaScreenSchema, StatementRef: s.StatementRef, BranchID: branch, Verdict: "survived", SolverBackend: "finite_grid", SandboxEnforced: true, IRSHA256: ir.SHA256(), EvaluatedFeasiblePoints: 1, TimestampUTC: timestamp()}
	if s.LeanStatement == "∀ (x : ℕ), x < 0" {
		r.Witness = map[string]string{"x": "1"}
		r.Verdict, r.WitnessReplayed = "falsified", true
		expected := proof.CanonicalExpectedModule(proof.CanonicalReplayImports(ir), s.LeanStatement)
		decl := "Solution.Vault.ar_refute_" + s.LeanStatementSHA256[:8] + ".refutation"
		source := "import Mathlib.Data.Nat.Notation\ntheorem " + decl + " : ¬ (" + s.LeanStatement + ") := by intro h; exact (by decide : ¬ ((1 : Nat) < 0)) (h 1)\n"
		receipt := proof.KernelReplayReceipt{SchemaVersion: proof.KernelReplayReceiptSchema, StatementRef: s.StatementRef, LeanStatement: s.LeanStatement, ExpectedTypeSource: expected, ExpectedTypeSHA256: digest([]byte(expected)), ChallengeSource: verifier.RefutationChallenge, SolutionSource: source, SourceSHA256: digest([]byte(source)), Witness: r.Witness}
		receipt.VerifierReceipt = verifier.Receipt{TargetDecl: decl, ExpectedTypeSHA256: receipt.ExpectedTypeSHA256, SolutionFiles: []verifier.FileDigest{{SHA256: receipt.SourceSHA256}}, ChallengeSHA256: digest([]byte(receipt.ChallengeSource)), Status: "verified", SandboxEnforced: true, ComparatorPass: true, LeancheckerPass: true}
		r.KernelReplaySHA256 = receipt.SHA256()
		env := proof.KernelReplayEnvelope{SchemaVersion: proof.KernelReplayEnvelopeSchema, Receipt: receipt}
		name := "pending-test-envelope.json"
		if len(authority) != 0 {
			a := authority[0]
			env.Signature, err = novelty.SignV3(a.TrustDir, a.Policy, novelty.V4KernelReplay, receipt)
			if err != nil {
				return r, err
			}
			name = "replay_receipts/" + r.KernelReplaySHA256 + ".json"
		}
		raw, err := novelty.Canonical(env)
		if err != nil {
			return r, err
		}
		pin, err := proof.PinDir(filepath.Join(root, proofDir))
		if err != nil {
			return r, err
		}
		defer pin.Close()
		if err = pin.WriteAtomic(name, raw); err != nil {
			return r, err
		}
	}
	if err := proof.AppendFalsify(root, r); err != nil {
		return r, err
	}
	if r.WitnessReplayed {
		err = proof.AppendObstruction(root, proof.ObstructionEvent{SchemaVersion: proof.ObstructionSchema, StatementRef: s.StatementRef, BranchID: branch, Reason: "falsified", ObstructionID: fmt.Sprintf("refuted-%s-%d", s.NodeID, s.NodeRevision), TimestampUTC: timestamp()})
	}
	return r, err
}

func testServices(t *testing.T, r *runfixture.Run) engineServices {
	t.Helper()
	budget, err := proof.NewBudgetAtDir(t.TempDir())
	must(t, err)
	t.Cleanup(func() { must(t, budget.Close()) })
	return engineServices{budget: budget, screen: fixtureScreen, check: func(ctx context.Context, root, branch string, s proof.SubLemmaCheckSpec) (proof.SubLemmaScreenRecord, error) {
		return fixtureCheck(ctx, root, branch, s, proof.Authority{TrustDir: filepath.Dir(r.K.Config.PolicyPath), Policy: r.K.P})
	},
		verify: func(context.Context, verifier.Options) (verifier.Receipt, error) { return verified(r), nil },
		repair: func(context.Context, proof.BranchRepairOptions) (proof.BranchRepairResult, error) {
			return proof.BranchRepairResult{SandboxEnforced: true}, nil
		},
		goal: func(context.Context, proof.HelperScreenOptions, *splitRequest) error {
			return errors.New("no goal at position")
		},
		retire: func(id string) error { return fmt.Errorf("unexpected retirement: %s", id) },
		actor: func(context.Context, runnerRequest) ([]byte, error) {
			return nil, errors.New("unexpected model compute")
		},
	}
}

func engineLedger(t testing.TB, r *runfixture.Run) []proof.RunLedgerEntry {
	t.Helper()
	entries, err := proof.VerifyRunLedger(r.Dir, r.K.P, r.P.RunID)
	must(t, err)
	return entries
}

func assertEpochs(t testing.TB, r *runfixture.Run, waves, launches int) {
	t.Helper()
	entries := engineLedger(t, r)
	s, err := replayLedger(entries)
	must(t, err)
	var workers int
	for _, entry := range entries {
		if entry.Event == "worker_launched" && entry.Role != "critic" {
			workers++
		}
	}
	if s.epochs != waves || workers != launches || len(s.pending) != 0 {
		t.Fatal("invalid epoch ledger", s, workers)
	}
	g := artifact[GuardState](t, r, guardPath)
	m := artifact[RunMeta](t, r, metaPath)
	if g.WavesCompleted != waves || !g.valid(r.P, m) || m.WavesUsed != waves || !slices.Equal(s.families, m.ContributingFamilies) {
		t.Fatal(g, m)
	}
}

func watchGraph(t *testing.T, r *runfixture.Run, svc *engineServices) *[]string {
	t.Helper()
	var checkpoints []string
	svc.published = func(event string) error {
		g := artifact[proof.ProofGraph](t, r, graphPath)
		if g.GraphVersion != len(checkpoints)+1 || g.CheckpointEvent != event || len(g.Nodes) == 0 {
			return fmt.Errorf("bad publication %s version %d", event, g.GraphVersion)
		}
		for _, n := range g.Nodes {
			if n.NodeRevision < 1 || len(n.LeanStatementSHA256) != 64 {
				return fmt.Errorf("unbound node %s", n.ID)
			}
		}
		if _, err := g.ProjectLeanIndex(r.Dir); err != nil {
			return err
		}
		checkpoints = append(checkpoints, event)
		return nil
	}
	return &checkpoints
}

func queueHint(t *testing.T, r *runfixture.Run, id string) {
	t.Helper()
	root, err := openDir(r.Dir)
	must(t, err)
	defer root.Close()
	must(t, AppendHint(root, HintEvent{HintID: id, Body: "Consider addition", Status: "queued", Timestamp: timestamp()}))
}

func assertACK(t *testing.T, r *runfixture.Run, id, source string) {
	t.Helper()
	history, err := parseHints(load(t, r.Path(hintLog)))
	must(t, err)
	var statuses []string
	for _, h := range history {
		if h.HintID == id {
			statuses = append(statuses, h.Status)
		}
	}
	if !slices.Equal(statuses, []string{"queued", "delivered", "acknowledged"}) {
		t.Fatal(statuses)
	}
	acks, err := parseHints(load(t, r.Path(hintACK)))
	must(t, err)
	if len(acks) != 1 || acks[0].Source != source || acks[0].HintID != id || acks[0].Wave != 1 {
		t.Fatal(acks)
	}
	if got := artifact[[]HintEvent](t, r, hintInbox); len(got) != 0 {
		t.Fatal("unfolded ACK", got)
	}
}

func TestV4KernelReplayMigrationAndObstructionQuarantine(t *testing.T) {
	for _, schema := range []string{proof.SubLemmaScreenSchemaV1, proof.SubLemmaScreenSchema} {
		t.Run(schema, func(t *testing.T) {
			dir := t.TempDir()
			must(t, proof.InitProofLogs(dir))
			root, err := os.OpenRoot(dir)
			must(t, err)
			defer root.Close()
			e := proofEngine{controller: &controller{run: &run{root: root}}, screened: map[screenKey]proof.SubLemmaScreenRecord{}}
			n := testNode("bad", "∀ (x : ℕ), x < 0")
			s := plannedCheck("b01", n)
			ir, err := proof.TranslateSubLemma(s)
			must(t, err)
			r := proof.SubLemmaScreenRecord{SchemaVersion: schema, StatementRef: s.StatementRef, BranchID: "b01", TimestampUTC: timestamp(), Verdict: "falsified", SolverBackend: "z3", WitnessReplayed: true, Witness: map[string]string{"x": "1"}, SandboxEnforced: true, IRSHA256: ir.SHA256()}
			if schema == proof.SubLemmaScreenSchema {
				r.KernelReplaySHA256 = digest(nil)
			}
			must(t, proof.AppendFalsify(dir, r))
			must(t, proof.AppendObstruction(dir, proof.ObstructionEvent{SchemaVersion: proof.ObstructionSchema, StatementRef: r.StatementRef, BranchID: r.BranchID, Reason: "falsified", ObstructionID: "stale", TimestampUTC: timestamp()}))
			plans := []proof.BlueprintBranch{testBranch("b01", n)}
			err = e.alignRevisions(plans)
			if (err != nil) != (schema == proof.SubLemmaScreenSchema) {
				t.Fatal("unexpected replay verification", err)
			}
			got := plans[0].Nodes[0]
			if schema == proof.SubLemmaScreenSchemaV1 && (got.NodeRevision != 2 || got.FalsifySpec.NodeRevision != 2) || len(e.screened) != 0 {
				t.Fatal(got, e.screened)
			}
			err = e.absorbObstructions()
			if schema == proof.SubLemmaScreenSchemaV1 {
				must(t, err)
				if e.observed != 1 {
					t.Fatal("obstruction not quarantined")
				}
			} else if err == nil {
				t.Fatal("unauthenticated v2 accepted")
			}
			if len(e.graph.Nodes) != 0 {
				t.Fatal("historical screen materialized")
			}
			node := plannedNode("b01", n)
			node.Status = "falsified"
			node.ObstructionIDs = []string{"stale"}
			g := proof.ProofGraph{Nodes: []proof.ProofNode{node}}
			if e.checkNodeEvidence(g, proof.ProofProvenance{EngineVersion: "0.5.0.dev1"}) == nil {
				t.Fatal("unsigned active node")
			}
			if schema == proof.SubLemmaScreenSchemaV1 {
				for _, version := range []string{"0.4.0", "0.4.1"} {
					must(t, e.checkNodeEvidence(g, proof.ProofProvenance{EngineVersion: version}))
				}
			}
		})
	}
}

// Interrupt an actual controller after the active blueprint checkpoint. Populate
// its recursive split exactly as persisted by the old controller before restart.
func interruptedBranch(t *testing.T, child proof.BlueprintNode, schema string) (*runfixture.Run, proof.ProofGraph) {
	t.Helper()
	r := sample(t)
	moonshot(t, r)
	svc := testServices(t, r)
	base := testNode("base", "1 = 1")
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role == "critic" {
			return criticPASSReply(ctx, req)
		}
		if req.Role != "strategist" {
			return nil, errors.New("unexpected formalizer")
		}
		return novelty.Canonical(testPlan("blueprint", testBranch("b01", base)))
	}
	stop := errors.New("simulated interruption")
	svc.published = func(event string) error {
		if event == "strategist:blueprint" {
			return stop
		}
		return nil
	}
	_, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
	if !errors.Is(err, stop) {
		t.Fatal(err)
	}
	g := artifact[proof.ProofGraph](t, r, graphPath)
	child.Depth, child.ParentNodeID = 2, base.NodeID
	sibling := testChildren(base.NodeID, 2, "sibling")[0]
	base.Deps = []string{child.NodeID, sibling.NodeID}
	plan := testPlan("split_sorry", testBranch("b01", base, child, sibling))
	plan.Branches[0].LineageID = "l01"
	plan.Branches[0].SplitParentCriticSHA256 = digest(load(t, r.Path(proofDir+"/critic_reviews/1_l01_r0.json")))
	must(t, plan.Validate())
	testkeys.Write(t, r.Path(blueprintPath), plan)
	for _, item := range plan.Branches[0].Nodes {
		n := plannedNode("b01", item)
		n.Status = "active"
		setNode(&g, n)
		if item.NodeID != child.NodeID {
			ir, err := proof.TranslateSubLemma(plannedCheck("b01", item))
			must(t, err)
			must(t, proof.AppendFalsify(r.Dir, proof.SubLemmaScreenRecord{
				SchemaVersion: schema, StatementRef: n.StatementRef(), BranchID: n.BranchID,
				Verdict: "survived", SolverBackend: "z3", SandboxEnforced: true,
				IRSHA256: ir.SHA256(), TimestampUTC: timestamp(),
			}))
		}
	}
	g.GraphVersion++
	g.CheckpointEvent = "strategist:split_sorry"
	must(t, g.Validate())
	testkeys.Write(t, r.Path(graphPath), g)
	return r, g
}

func recoverBranch(t *testing.T, r *runfixture.Run, svc engineServices) proof.ProofGraph {
	t.Helper()
	o := proofOptions(r, "")
	o.Recover = true
	m, err := runEngine(t.Context(), o, svc, time.Minute)
	must(t, err)
	if m.Status != interrupted || m.WavesUsed != 1 {
		t.Fatal(m)
	}
	runCheck(t, r, 5, 5, "")
	return artifact[proof.ProofGraph](t, r, graphPath)
}

func TestV4LegacyDerivedPruningRecovery(t *testing.T) {
	for _, tc := range []struct{ reason, statement, verdict string }{
		{"critical_node_falsified", "∀ (x : ℕ), x = x", "survived"},
		{"recursive_child_falsified", "∀ (x : ℕ), x = x", "survived"},
		{"critical_node_falsified", "∀ (x : ℕ), x < 0", "falsified"},
	} {
		t.Run(tc.reason+"/"+tc.verdict, func(t *testing.T) {
			child := testNode("critical", tc.statement)
			child.NodeRevision, child.FalsifySpec.NodeRevision = 3, 3
			r, g := interruptedBranch(t, child, proof.SubLemmaScreenSchemaV1)
			s := plannedCheck("b01", child)
			ir, err := proof.TranslateSubLemma(s)
			must(t, err)
			legacy := proof.SubLemmaScreenRecord{SchemaVersion: proof.SubLemmaScreenSchemaV1, StatementRef: s.StatementRef, BranchID: "b01", TimestampUTC: timestamp(), Verdict: "falsified", SolverBackend: "z3", WitnessReplayed: true, Witness: map[string]string{"x": "1"}, SandboxEnforced: true, IRSHA256: ir.SHA256()}
			must(t, proof.AppendFalsify(r.Dir, legacy))
			appendEvent := func(n *proof.ProofNode, id, why string) {
				must(t, proof.AppendObstruction(r.Dir, proof.ObstructionEvent{SchemaVersion: proof.ObstructionSchema, StatementRef: n.StatementRef(), BranchID: n.BranchID, Reason: why, ObstructionID: id, TimestampUTC: timestamp()}))
				n.ObstructionIDs = append(n.ObstructionIDs, id)
			}
			appendEvent(graphNode(&g, s.NodeID), "direct", "falsified")
			for i := range g.Nodes[1:] {
				n := &g.Nodes[i+1]
				appendEvent(n, "derived-"+n.ID, tc.reason)
				n.Status = "pruned"
				if n.ID == s.NodeID {
					n.Status = "falsified"
				}
			}
			testkeys.Write(t, r.Path(graphPath), g)
			before := load(t, r.Path(obstructionPath))
			root, err := os.OpenRoot(r.Dir)
			must(t, err)
			defer root.Close()
			run := &run{root: root, policy: r.K.P}
			sibling := proof.ProofGraph{Nodes: []proof.ProofNode{*graphNode(&g, "b01:sibling")}}
			if run.checkNodeEvidence(sibling, proof.ProofProvenance{EngineVersion: "0.5.0"}) == nil {
				t.Fatal("legacy sibling retained live authority")
			}
			for _, v := range []string{"v0.4.0", "v0.4.1"} {
				must(t, run.checkNodeEvidence(g, proof.ProofProvenance{EngineVersion: v}))
			}
			svc := testServices(t, r)
			check, calls := svc.check, 0
			svc.check = func(ctx context.Context, dir, branch string, spec proof.SubLemmaCheckSpec) (proof.SubLemmaScreenRecord, error) {
				calls++
				if spec.NodeID != s.NodeID || spec.NodeRevision != 4 || spec.LeanStatement != s.LeanStatement {
					t.Fatal(spec)
				}
				return check(ctx, dir, branch, spec)
			}
			g = recoverBranch(t, r, svc)
			after := load(t, r.Path(obstructionPath))
			if !bytes.HasPrefix(after, before) || tc.verdict == "survived" && !bytes.Equal(before, after) {
				t.Fatal("legacy obstruction log changed")
			}
			for _, n := range g.Nodes[1:] {
				want, count := "proposed", 0
				if tc.verdict == "falsified" {
					want, count = "pruned", 1
					if n.ID == s.NodeID {
						want, count = "falsified", 2
					}
				}
				if n.Status != want || len(n.ObstructionIDs) != count || slices.Contains(n.ObstructionIDs, "derived-"+n.ID) || slices.Contains(n.ObstructionIDs, "direct") {
					t.Fatal(n)
				}
			}
			rows, err := readEvidenceLog[proof.SubLemmaScreenRecord](root, falsifyPath, "")
			must(t, err)
			if len(rows) != 4 || rows[3].SchemaVersion != proof.SubLemmaScreenSchema || rows[3].NodeRevision != 4 || rows[3].Verdict != tc.verdict || graphNode(&g, s.NodeID).NodeRevision != 4 || len(g.Nodes) != 4 {
				t.Fatal(rows, g)
			}
			plan := artifact[proof.BlueprintPlan](t, r, blueprintPath)
			must(t, plan.Validate())
			if plan.Branches[0].Nodes[1].NodeRevision != 4 {
				t.Fatal(plan)
			}
			recoverBranch(t, r, svc)
			if calls != 1 || !bytes.Equal(after, load(t, r.Path(obstructionPath))) {
				t.Fatal("non-idempotent migration", calls)
			}
		})
	}
}

func TestV4WarningRestartParity(t *testing.T) {
	measure := func(withWarning bool) (map[string]string, int) {
		n := testNode("defect", "∀ x : ℝ, x ≤ 0 → 1 ≤ x → False")
		fixture, _ := interruptedBranch(t, n, proof.SubLemmaScreenSchema)
		dir := fixture.Dir
		s := plannedCheck("b01", n)
		ir, err := proof.TranslateSubLemma(s)
		must(t, err)
		r := proof.SubLemmaScreenRecord{SchemaVersion: proof.SubLemmaScreenSchema, StatementRef: s.StatementRef, BranchID: "b01", TimestampUTC: timestamp(), Verdict: "inconclusive_empty_domain", SolverBackend: "z3", SandboxEnforced: true, IRSHA256: ir.SHA256()}
		if withWarning {
			w := proof.FalsifyWarning{SchemaVersion: proof.FalsifyWarningSchema, StatementRef: s.StatementRef, BranchID: "b01", TimestampUTC: timestamp(), IRSHA256: r.IRSHA256, PointScale: 1, SolverBackend: "z3", EvidenceKind: "exact_unsat", DefectClass: "infeasible_hypotheses"}
			w.WarningID = "warn-" + digest([]byte("b01:"+s.NodeID+":1:"+s.LeanStatementSHA256+":"+w.DefectClass))
			must(t, w.Validate())
			raw, err := novelty.Canonical(w)
			must(t, err)
			must(t, os.WriteFile(filepath.Join(dir, warningPath), append(raw, '\n'), 0600))
		}
		must(t, proof.AppendFalsify(dir, r))
		g := recoverBranch(t, fixture, testServices(t, fixture))
		statuses, pruned := map[string]string{}, 0
		for _, node := range g.Nodes[1:] {
			statuses[node.ID] = node.Status
			if node.Status == "pruned" || node.Status == "falsified" {
				pruned++
			}
		}
		if len(statuses) != 3 || (len(load(t, fixture.Path(warningPath))) > 0) != withWarning {
			t.Fatal(statuses)
		}
		return statuses, pruned
	}
	warning, pw := measure(true)
	control, pc := measure(false)
	raw, err := json.Marshal(map[string]any{"nodes_with_warning": warning, "nodes_control": control, "pruned_with_warning": pw, "pruned_control": pc})
	must(t, err)
	t.Logf("W1_RESTART_PARITY=%s", raw)
	if pw != 0 || pc != 0 || !reflect.DeepEqual(warning, control) || warning["b01:defect"] != "active" {
		t.Fatal(string(raw))
	}
}

func TestV4FastPassFrozenWinAndACK(t *testing.T) {
	r := sample(t)
	admit(t, r)
	queueHint(t, r, "h1")
	svc := testServices(t, r)
	events := watchGraph(t, r, &svc)
	var retired bool
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		defer func() { retired = true }()
		if req.Role != "formalizer" || req.RWDir != r.Path(branchDir(fastPass)+"/Solution") || req.ToolSocket == "" || req.TimeoutSec < 1 || req.TimeoutSec > 480 {
			t.Fatal("wrong Fast Pass domain", req.Role, req.RWDir, req.TimeoutSec)
		}
		assertAbsent(t, r.Path(solutionDir), r.Path(metaPath), r.Path(proofDir+"/.strategist_token"))
		if st, err := os.Lstat(req.ToolSocket); err != nil || st.Mode()&os.ModeSocket == 0 {
			t.Fatal("no tool socket", err)
		}
		var delivered []HintEvent
		must(t, novelty.Decode(req.Evidence[hintInbox], &delivered))
		assertAbsent(t, r.Path(fastPassHints))
		if !slices.Equal(hintIDs(delivered), []string{"h1"}) {
			t.Fatal(delivered)
		}
		entries := engineLedger(t, r)
		if len(entries) != 3 || entries[0].Event != "contributor_enrolled" || entries[1].Epoch != 1 || entries[2].ControllerTabID != req.ControllerTabID {
			t.Fatal("launch without prior reservation", entries)
		}
		return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
	}
	svc.screen = func(ctx context.Context, o proof.HelperScreenOptions) (proof.ScreenedSolution, error) {
		if !retired {
			t.Fatal("screened before retirement")
		}
		if !slices.Equal(artifact[[]string](t, r, fastPassHints), []string{"h1"}) {
			t.Fatal("wrong completed delivery")
		}
		assertACK(t, r, "h1", fastPassSource)
		return fixtureScreen(ctx, o)
	}
	svc.verify = func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
		if !retired || strings.HasPrefix(o.SolutionPath, r.Dir) || o.Timeout > 8*time.Minute || o.Clearance.ReplayArchive {
			t.Fatal("unfrozen kernel input")
		}
		if got := string(load(t, filepath.Join(o.SolutionPath, "Main.lean"))); got != solution {
			t.Fatal(got)
		}
		assertAbsent(t, r.Path(solutionDir), r.Path(auditPath))
		lease, err := svc.budget.AcquireInteractive(ctx)
		must(t, err)
		defer lease.Close()
		d, cancel := context.WithTimeout(ctx, 20*time.Millisecond)
		defer cancel()
		if more, err := svc.budget.AcquireBatch(d); !errors.Is(err, context.DeadlineExceeded) {
			if more != nil {
				more.Close()
			}
			t.Fatal("batch permit missing", err)
		}
		return verified(r), nil
	}
	m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
	must(t, err)
	if m.Stage4Mode != fastPass || m.Status != proved || m.WallMinutes != 1 || string(load(t, r.Path(mainPath))) != solution {
		t.Fatal(m)
	}
	assertACK(t, r, "h1", fastPassSource)
	assertEpochs(t, r, 1, 1)
	for _, event := range []string{"intake", "fast_pass_start", "checkpoint:fast_pass", "fast_pass_end"} {
		if !slices.Contains(*events, event) {
			t.Fatal(*events)
		}
	}
	g := artifact[proof.ProofGraph](t, r, graphPath)
	if g.GraphVersion <= len(*events) || g.Phase != "verified" {
		t.Fatal(g)
	}
	if _, err := g.ProjectLeanIndex(r.Dir); err != nil {
		t.Fatal(err)
	}
	if rec := artifact[proof.SimplifyReceipt](t, r, simplifyPath); rec.Outcome != m.SimplifyOutcome || rec.Validate() != nil || rec.Tier2Passes > 2 {
		t.Fatal(rec)
	}
	runCheck(t, r, 5, 0, "")
}

func TestV4FailedFastPassCannotACKOnRecovery(t *testing.T) {
	t.Parallel()
	r := sample(t)
	admit(t, r)
	queueHint(t, r, "h1")
	svc := testServices(t, r)
	crash := errors.New("launch failed")
	svc.actor = func(context.Context, runnerRequest) ([]byte, error) { return nil, crash }
	o := proofOptions(r, "")
	if _, err := runEngine(t.Context(), o, svc, time.Minute); !errors.Is(err, crash) {
		t.Fatal(err)
	}
	o.Recover = true
	_, err := runEngine(t.Context(), o, svc, time.Minute)
	must(t, err)
	assertAbsent(t, r.Path(fastPassHints), r.Path(hintACK))
	if ids := hintIDs(artifact[[]HintEvent](t, r, hintInbox)); !slices.Equal(ids, []string{"h1"}) {
		t.Fatal(ids)
	}
}

func TestV4EpochReservationAndFastPassTimeout(t *testing.T) {
	r := sample(t)
	r.P.BudgetCap = admission.BudgetCap{MaxWallMinutes: 8, MaxWaves: 2, StallWaves: 1}
	admit(t, r)
	svc := testServices(t, r)
	var timedOut atomic.Bool
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role == "critic" {
			return criticPASSReply(ctx, req)
		}
		if strings.Contains(req.RWDir, "/fast_pass/") {
			<-ctx.Done()
			timedOut.Store(true)
			return nil, ctx.Err()
		}
		if req.Role == "strategist" {
			g := artifact[GuardState](t, r, guardPath)
			if !timedOut.Load() || g.WavesCompleted != 2 || g.ConsecutiveStallWaves != 0 {
				t.Fatal("Fast Pass consumed portfolio stall", g)
			}
			return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True"))))
		}
		return []byte(`{}`), nil
	}
	o := proofOptions(r, "")
	o.FastPassMinutes = -5
	start := time.Now()
	m, err := runEngine(t.Context(), o, svc, time.Second)
	if !errors.Is(err, ErrGuardStop) || time.Since(start) < time.Second || m.Stage4Mode != portfolio || m.Status != exhausted {
		t.Fatal(m, err)
	}
	assertEpochs(t, r, 2, 3)
	must(t, checkBarrier(load(t, r.Path(barrierPath))))
	runCheck(t, r, 5, 5, "")
}

func TestV4MoonshotBranchLocalProgressAndEmptyAttempt(t *testing.T) {
	t.Parallel()
	for _, empty := range []bool{false, true} {
		t.Run(fmt.Sprintf("empty=%v", empty), func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			svc := testServices(t, r)
			events := watchGraph(t, r, &svc)
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				if req.Role == "critic" {
					return criticPASSReply(ctx, req)
				}
				var guard GuardState
				if err := novelty.Decode(req.Evidence[guardPath], &guard); err != nil {
					return nil, err
				}
				if guard.ConsecutiveStallWaves != 0 {
					return nil, errors.New("premature moonshot stall")
				}
				if req.Role == "strategist" {
					return novelty.Canonical(testPlan("blueprint", testBranch("b02", testNode("rear", "True")), testBranch("b01", testNode("front", "True"))))
				}
				if strings.Contains(req.RWDir, "fast_pass") {
					return nil, errors.New("moonshot ran Fast Pass")
				}
				count := 1
				if strings.Contains(req.RWDir, "/b02/") {
					count = 3
					if guard.WavesCompleted == 1 {
						count = 4
					}
				}
				if empty {
					count = 0
				}
				return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(strings.Repeat("sorry\n", count)), 0600)
			}
			m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
			if !errors.Is(err, ErrGuardStop) || m.Status != barrier || m.Stage4Mode != portfolio {
				t.Fatal(m, err)
			}
			waves := 3
			if empty {
				waves = 1
			} else if !slices.Contains(*events, "reallocate:b02") || !slices.Contains(*events, "pruned:b01:stalled_checks") {
				t.Fatal(*events)
			}
			assertEpochs(t, r, waves, waves*3)
			if g := artifact[GuardState](t, r, guardPath); g.ConsecutiveStallWaves != 1 {
				t.Fatal(g)
			}
			assertAbsent(t, r.Path(fastPassHints), r.Path(auditPath))
			runCheck(t, r, 5, 5, "")
		})
	}
}

func TestV4RecursiveSplitScreensBeforeResume(t *testing.T) {
	t.Parallel()
	for _, refuteAgain := range []bool{false, true} {
		t.Run(fmt.Sprintf("refuteAgain=%v", refuteAgain), func(t *testing.T) { recursiveSplit(t, refuteAgain) })
	}
}

func recursiveSplit(t *testing.T, refuteAgain bool) {
	r := sample(t)
	moonshot(t, r)
	svc := testServices(t, r)
	events := watchGraph(t, r, &svc)
	splits := 0
	var turns atomic.Int32
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role == "critic" {
			return criticPASSReply(ctx, req)
		}
		if req.Role == "formalizer" {
			n := turns.Add(1)
			if n == 3 {
				if refuteAgain || bytes.Count(req.Evidence[falsifyPath], []byte{'\n'}) != 7 {
					return nil, errors.New("resumed with unscreened or refuted revision")
				}
				return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
			}
			name := "base"
			if n == 2 {
				name = "left"
			}
			if got := bytes.Count(req.Evidence[falsifyPath], []byte{'\n'}); got != int(n*2-1) {
				return nil, fmt.Errorf("resumed before child screening: %d", got)
			}
			body := "namespace Solution.Main\nlemma " + name + " : 1 = 1 := by sorry\nend Solution.Main\n"
			if !refuteAgain && n == 1 {
				body += "lemma extra : True := by sorry\n" // progress into the third epoch
			}
			return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(body), 0600)
		}
		if strings.Contains(req.Task, `"mode":"split_sorry"`) {
			splits++
			if !strings.Contains(req.Task, `"plain_goal":"1 = 1"`) || !strings.Contains(req.Task, `"local_hypotheses":["n : Nat"]`) || !bytes.Contains(req.Evidence[vaultPath], []byte("entries")) {
				t.Fatal("missing recursive evidence", req.Task)
			}
			children := testChildren("base", 2, "left", "right")
			if splits > 3 {
				t.Fatal("third split on left")
			}
			if splits == 3 {
				var prior proof.BlueprintPlan
				must(t, novelty.Decode(req.Evidence[blueprintPath], &prior))
				left, _ := nodeByID(prior.Branches[0].Nodes, "left")
				if len(prior.Branches[0].Nodes) != 3 || len(left.Deps) != 0 || !bytes.Contains(req.Evidence[obstructionPath], []byte("refuted-b01:ll-1")) || !strings.Contains(req.Task, `"parent_node_id":"left"`) {
					t.Fatal("stale split or missing obstruction", prior)
				}
				children = testChildren("left", 3, "newl", "newr")
			}
			if splits == 2 {
				children = testChildren("left", 3, "ll", "lr")
			}
			if splits == 2 || splits == 3 && refuteAgain {
				refuted := testNode(children[0].NodeID, "∀ (x : ℕ), x < 0")
				refuted.ParentNodeID, refuted.Depth = "left", 3
				children[0] = refuted
			}
			return novelty.Canonical(testPlan("split_sorry", testBranch("b01", children...)))
		}
		if splits > 0 {
			p := artifact[proof.BlueprintPlan](t, r, blueprintPath)
			p.Mode = "blueprint"
			return novelty.Canonical(p)
		}
		return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "1 = 1"))))
	}
	svc.goal = func(ctx context.Context, o proof.HelperScreenOptions, q *splitRequest) error {
		if q.Depth != splits+1 || q.Line != 2 || q.Column <= 1 || q.File != "Solution/Main.lean" {
			return fmt.Errorf("wrong sorry site: %+v", q)
		}
		return decodeGoal([]byte(`{"structuredContent":{"goals":["n : Nat\n⊢ 1 = 1"]}}`), q)
	}
	m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
	if splits != 3 || !slices.Contains(*events, "revise_split:b01:left") || slices.Contains(*events, "pruned:b01:recursive_child_falsified") != refuteAgain {
		t.Fatal(m, err, splits, *events)
	}
	g := artifact[proof.ProofGraph](t, r, graphPath)
	if !slices.Equal(graphNode(&g, "b01:base").Deps, []string{"b01:left", "b01:right"}) || !slices.Equal(graphNode(&g, "b01:left").Deps, []string{"b01:newl", "b01:newr"}) || graphNode(&g, "b01:ll").Status != "falsified" {
		t.Fatal(g, *events)
	}
	if bytes.Count(load(t, r.Path(falsifyPath)), []byte{'\n'}) != 7 {
		t.Fatal("did not screen every split node exactly once")
	}
	if refuteAgain {
		if !errors.Is(err, ErrGuardStop) || m.Status != barrier || turns.Load() != 2 || graphNode(&g, "b01:newl").Status != "falsified" {
			t.Fatal(m, err, turns.Load())
		}
		assertEpochs(t, r, 2, 7)
		runCheck(t, r, 5, 5, "")
	} else {
		if err != nil || m.Status != proved || turns.Load() != 3 {
			t.Fatal(m, err, turns.Load())
		}
		assertEpochs(t, r, 3, 9)
		runCheck(t, r, 5, 0, "")
	}
}

func TestV4SplitColumnAndConstraintInsertion(t *testing.T) {
	prefix := `theorem base : True := by have h := "sorry"; /- λ /- admit -/ sorry -/ `
	q := splitTarget(newBranch("b01"), map[string][]byte{"Solution/Main.lean": []byte(prefix + "sorry -- admit\n")}, "base")
	if q == nil || q.Column != len([]rune(prefix))+1 {
		t.Fatal(q)
	}
	old := testNode("x", "∀ (x : ℕ), x > 0 → x = x")
	if !addedPremise(old, testNode("x", "∀ (x : ℕ), x < 5 → x > 0 → x = x")) || addedPremise(old, testNode("x", "∀ (x : ℕ), x < 5 → x > 1 → x = x")) {
		t.Fatal("inserted premise must preserve existing constraints")
	}
}

func TestV4PlannedHelperRevisions(t *testing.T) {
	t.Parallel()
	for _, mode := range []string{"survived", "refuted", "reverted_split"} {
		t.Run(mode, func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			r.P.BudgetCap.MaxWaves = 2
			admit(t, r)
			svc := testServices(t, r)
			watchGraph(t, r, &svc)
			const original = "∀ (x : ℕ), x ≥ 0"
			aux := testNode("aux", original)
			aux.Critical = false
			var turns int
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				if req.Role == "critic" {
					return criticPASSReply(ctx, req)
				}
				var guard GuardState
				if err := novelty.Decode(req.Evidence[guardPath], &guard); err != nil {
					return nil, err
				}
				if req.Role == "formalizer" {
					if strings.Contains(req.RWDir, "/b02/") {
						return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte("sorry\n"), 0600)
					}
					turns++
					body := "lemma base : 1 = 1 := by sorry\n"
					if guard.WavesCompleted == 2 {
						body = "lemma pending : True := by sorry\n"
					}
					return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(body), 0600)
				}
				if strings.Contains(req.Task, `"mode":"split_sorry"`) {
					return novelty.Canonical(testPlan("split_sorry", testBranch("b01", testChildren("base", 2, "left", "right")...)))
				}
				p := testPlan("blueprint", testBranch("b01", testNode("base", "1 = 1"), aux))
				if mode == "refuted" {
					// The sibling makes progress even when aux blocks b01.
					p.Branches = append(p.Branches, testBranch("b02", testNode("b", "True")))
				}
				if guard.WavesCompleted == 2 {
					if !strings.Contains(req.Task, `"node_revision":3`) {
						return nil, errors.New("stale Strategist revision floor")
					}
					if mode == "reverted_split" {
						must(t, novelty.Decode(req.Evidence[blueprintPath], &p))
						p.Mode = "blueprint"
						if len(p.Branches[0].Nodes) != 4 || p.Branches[0].Nodes[1].NodeRevision != 3 {
							t.Fatal("split lost fixed sibling", p)
						}
					} else if mode == "survived" {
						// This valid 1 -> 2 plan change races the Formalizer's rev 2.
						n := testNode("aux", "∀ (x : ℕ), x = x")
						n.Critical, n.NodeRevision, n.FalsifySpec.NodeRevision = false, 2, 2
						p.Branches[0].Nodes[1] = n
					}
				}
				return novelty.Canonical(p)
			}
			var edited bool
			svc.screen = func(ctx context.Context, o proof.HelperScreenOptions) (proof.ScreenedSolution, error) {
				if o.BranchID == "b02" {
					return fixtureScreen(ctx, o)
				}
				ref := o.Planned["Solution.Vault.aux.fact"]
				if turns == 2 && ref.NodeRevision != 3 {
					return proof.ScreenedSolution{}, fmt.Errorf("stale batch binding: %v", ref)
				}
				out, err := fixtureScreen(ctx, o)
				if err != nil {
					return out, err
				}
				if !edited {
					edited = true
					statements := []string{"∀ (x : ℕ), x < 0"}
					if mode == "survived" {
						statements[0] = "∀ (x : ℕ), 0 ≤ x"
					} else if mode == "reverted_split" {
						statements = append(statements, original)
					}
					for _, statement := range statements {
						ref.NodeRevision++
						ref.LeanStatementSHA256 = digest([]byte(statement))
						spec := proof.SubLemmaCheckSpec{SchemaVersion: proof.SubLemmaCheckSchema, StatementRef: ref, LeanStatement: statement, Kind: "auto"}
						record, err := fixtureCheck(ctx, o.RunRoot, o.BranchID, spec, o.Falsifier.Authority)
						if err != nil {
							return proof.ScreenedSolution{}, err
						}
						out.Records = []proof.SubLemmaScreenRecord{record}
					}
					if mode == "refuted" {
						return out, proof.ErrHelperFalsified
					}
				}
				return out, nil
			}
			if mode == "reverted_split" {
				svc.goal = func(_ context.Context, _ proof.HelperScreenOptions, q *splitRequest) error {
					q.Goal = "1 = 1"
					return nil
				}
			}
			m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
			if !errors.Is(err, ErrGuardStop) || m.WavesUsed != 2 || turns != 2 {
				t.Fatal(m, err, turns)
			}
			g := artifact[proof.ProofGraph](t, r, graphPath)
			n := graphNode(&g, "b01:aux")
			if n.NodeRevision != 3 || len(n.ObstructionIDs) != 0 || n.Status == "falsified" {
				t.Fatal(n)
			}
			runCheck(t, r, 4, 0, "")
		})
	}
}

func TestV4UnscreenedHelperEditCannotReachBatch(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	svc := testServices(t, r)
	const wrong = "∀ (x : ℕ), x < 0"
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role == "critic" {
			return criticPASSReply(ctx, req)
		}
		if req.Role == "strategist" {
			return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("aux", "∀ (x : ℕ), x ≥ 0"))))
		}
		body := "import Challenge\nnamespace Solution.Vault.aux\ntheorem fact : " + wrong + " := by sorry\nend Solution.Vault.aux\n"
		// Deliberately never connect to the interactive socket.
		return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Vault/aux.lean"), []byte(body), 0600)
	}
	var calls int
	svc.screen = func(ctx context.Context, o proof.HelperScreenOptions) (proof.ScreenedSolution, error) {
		calls++
		out, err := fixtureScreen(ctx, o)
		if err != nil {
			return out, err
		}
		ref := o.Planned["Solution.Vault.aux.fact"]
		if ref.NodeRevision != 1 || !bytes.Contains(out.Files["Solution/Vault/aux.lean"], []byte(wrong)) || ref.LeanStatementSHA256 == digest([]byte(wrong)) {
			return out, proof.ErrInvalid
		}
		ref.NodeRevision++
		ref.LeanStatementSHA256 = digest([]byte(wrong))
		spec := proof.SubLemmaCheckSpec{SchemaVersion: proof.SubLemmaCheckSchema, StatementRef: ref, LeanStatement: wrong, Kind: "auto"}
		_, err = fixtureCheck(ctx, o.RunRoot, o.BranchID, spec, o.Falsifier.Authority)
		if err != nil {
			return out, err
		}
		return proof.ScreenedSolution{}, proof.ErrHelperFalsified
	}
	svc.repair = func(context.Context, proof.BranchRepairOptions) (proof.BranchRepairResult, error) {
		t.Fatal("unscreened APOLLO")
		return proof.BranchRepairResult{}, nil
	}
	svc.harvest = func(context.Context, string, *proof.Budget, proof.VaultCandidate) (proof.VaultEntry, bool, error) {
		t.Fatal("unscreened Vault")
		return proof.VaultEntry{}, false, nil
	}
	_, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
	if !errors.Is(err, ErrGuardStop) || calls != 1 {
		t.Fatal(err, calls)
	}
	g := artifact[proof.ProofGraph](t, r, graphPath)
	n := graphNode(&g, "b01:aux")
	if n.Status != "falsified" || n.NodeRevision != 2 || n.LeanStatementSHA256 != digest([]byte(wrong)) {
		t.Fatal(n)
	}
	runCheck(t, r, 5, 5, "")
}

func TestV4ActiveHintTriageAndProseRejection(t *testing.T) {
	for _, prose := range []bool{true, false} {
		t.Run(fmt.Sprintf("prose=%v", prose), func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			svc := testServices(t, r)
			triaged := false
			delivered := make(chan struct{})
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				if req.Role == "critic" {
					return criticPASSReply(ctx, req)
				}
				if req.Role == "formalizer" {
					root, err := openDir(r.Dir)
					if err != nil {
						return nil, err
					}
					defer root.Close()
					if err := AppendHint(root, HintEvent{HintID: "h2", Body: "Try omega", Status: "queued", Timestamp: timestamp()}); err != nil {
						return nil, err
					}
					// Do not finish the Formalizer until triage is actually active.
					select {
					case <-delivered:
						return []byte(`{}`), nil
					case <-ctx.Done():
						return nil, ctx.Err()
					case <-time.After(5 * time.Second):
						return nil, errors.New("triage deferred to the next epoch")
					}
				}
				p := testPlan("blueprint", testBranch("b01", testNode("base", "True")))
				if strings.Contains(req.Task, `"mode":"hint_triage"`) {
					triaged = true
					close(delivered)
					p.Mode = "hint_triage"
					if !bytes.Contains(req.Evidence[hintInbox], []byte("h2")) {
						t.Fatal("missing triage delivery")
					}
					p.AcknowledgedHintIDs = []string{"h2"}
					p.HintPlanBindings = []proof.HintPlanBinding{{HintID: "h2", Action: "pivot_branch", BranchID: "b01", NodeIDs: []string{"base"}}}
					p.Branches[0].StrategySummary = "Change strategy"
					if !prose {
						p.Branches[0].Nodes[0].TacticFamily = "omega"
					}
				}
				return novelty.Canonical(p)
			}
			_, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
			if !triaged {
				t.Fatal("no active triage", err)
			}
			if prose {
				if err == nil || !strings.Contains(err.Error(), "pivot_no_structural_change") {
					t.Fatal(err)
				}
				assertAbsent(t, r.Path(hintACK), r.Path(provenancePath))
			} else {
				if !errors.Is(err, ErrGuardStop) {
					t.Fatal(err)
				}
				assertACK(t, r, "h2", "strategist_controller")
				assertEpochs(t, r, 1, 3)
				runCheck(t, r, 4, 0, "")
			}
			assertAbsent(t, r.Path(proofDir+"/.strategist_token"))
		})
	}
}

type proofTransport func(*http.Request) (*http.Response, error)

func (f proofTransport) RoundTrip(r *http.Request) (*http.Response, error) { return f(r) }

func TestV4StrategistTaskPublicLookupGuidance(t *testing.T) {
	for _, guidance := range []string{
		"When can_request_lookup is true",
		"a delivered hint requests a public lookup",
		"populate midproof_queries with {source,query,branch_id,top_k}",
		"only words from problem.json public_search_terms, basic math terms, or Mathlib types",
	} {
		if !strings.Contains(strategistTask, guidance) {
			t.Errorf("strategistTask missing %q", guidance)
		}
	}
}

func TestV4StrategistPrivateMidproofQuerySkippedSafely(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		name                string
		wantHTTP, wantTurns int
	}{
		{"all_private", 0, 1},
		{"mixed", 1, 2},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			svc := testServices(t, r)
			public := proof.MidproofQuery{Source: "arxiv_api", Query: "public mathematics", TopK: 1, BranchID: "b01"}
			private := public
			private.Query += " " + r.P.TargetDecl
			var requests, turns int
			svc.transport = proofTransport(func(req *http.Request) (*http.Response, error) {
				requests++
				if req.URL.Host != "export.arxiv.org" || req.URL.Query().Get("search_query") != `all:"public mathematics"` {
					return nil, errors.New("unexpected external query")
				}
				const feed = `<feed xmlns="http://www.w3.org/2005/Atom"></feed>`
				return &http.Response{StatusCode: 200, Header: http.Header{}, Body: io.NopCloser(strings.NewReader(feed))}, nil
			})
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				if req.Role == "critic" {
					return criticPASSReply(ctx, req)
				}
				if req.Role == "formalizer" {
					return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
				}
				turns++
				p := testPlan("blueprint", testBranch("b01", testNode("base", "True")))
				if turns == 1 {
					p.MidproofQueries = []proof.MidproofQuery{private}
					if tc.wantHTTP == 1 {
						p.MidproofQueries = append(p.MidproofQueries, public)
					}
				} else {
					var prior proof.BlueprintPlan
					must(t, novelty.Decode(req.Evidence[blueprintPath], &prior))
					if !slices.Equal(prior.MidproofQueries, []proof.MidproofQuery{public}) || strings.Contains(req.Task, private.Query) {
						t.Fatal("rejected query leaked into refinement")
					}
					if len(req.Evidence[proofDir+"/retrieved_refs/q-001.json"]) == 0 || !strings.Contains(req.Task, "Required dispositions: q-001 (1 unauthorized query blocked by privacy filter with 0 external calls.)") {
						t.Fatal("missing public lookup or refinement instructions")
					}
					p.QueryDispositions = []proof.QueryDisposition{{QueryID: "q-001", Disposition: "discarded", DiscardReason: "No hits"}}
				}
				return novelty.Canonical(p)
			}
			m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
			must(t, err)
			if m.Status != proved || requests != tc.wantHTTP || turns != tc.wantTurns {
				t.Fatalf("status=%s HTTP calls=%d strategist turns=%d", m.Status, requests, turns)
			}
			plan := artifact[proof.BlueprintPlan](t, r, blueprintPath)
			if plan.MidproofQueries == nil || len(plan.MidproofQueries) != 0 {
				t.Fatal("expected empty midproof_queries in final plan")
			}
			if tc.wantHTTP == 0 {
				assertAbsent(t, r.Path(tracePath))
				return
			}
			trace := artifact[proof.CitationsTrace](t, r, tracePath)
			if len(trace.Entries) != 1 || trace.Entries[0].QueryID != "q-001" || trace.Entries[0].QuerySHA256 != digest([]byte(public.Query)) || trace.Entries[0].Status != "delivered" {
				t.Fatal("expected only the public lookup in citations trace")
			}
		})
	}
}

func TestV4StrategistTokenAndMandatoryQueryDispositions(t *testing.T) {
	t.Parallel()
	for _, omit := range []bool{true, false} {
		t.Run(fmt.Sprintf("omit=%v", omit), func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			svc := testServices(t, r)
			var requests, turns int
			var priorLease *os.File
			token := r.Path(proofDir + "/.strategist_token")
			svc.transport = proofTransport(func(req *http.Request) (*http.Response, error) {
				requests++
				if req.URL.Host != "export.arxiv.org" || fileExists(token) != nil {
					return nil, proof.ErrStrategist
				}
				data := `<feed xmlns="http://www.w3.org/2005/Atom"><entry><id>http://arxiv.org/abs/2401.00001v2</id><title>First</title><summary>Arithmetic</summary></entry></feed>`
				return &http.Response{StatusCode: 200, Header: http.Header{}, Body: io.NopCloser(strings.NewReader(data))}, nil
			})
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				if req.Role == "critic" {
					return criticPASSReply(ctx, req)
				}
				if req.Role == "formalizer" {
					if !os.IsNotExist(fileExists(token)) {
						return nil, errors.New("token leaked into formalizer phase")
					}
					return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
				}
				turns++
				if st, err := os.Lstat(token); err != nil || st.Mode() != 0600 || req.RWDir != "" || req.ToolSocket != "" {
					t.Fatal("Strategist lease or mount", err)
				}
				p := testPlan("blueprint", testBranch("b01", testNode("base", "True")))
				if turns == 1 {
					var openErr error
					priorLease, openErr = os.Open(token)
					must(t, openErr)
					t.Cleanup(func() { priorLease.Close() })
					p.MidproofQueries = []proof.MidproofQuery{{Source: "arxiv_api", Query: "public mathematics", TopK: 1, BranchID: "b01"}}
				} else {
					before, err := priorLease.Stat()
					must(t, err)
					after, err := os.Lstat(token)
					must(t, err)
					if os.SameFile(before, after) {
						t.Fatal("capability reused across turns")
					}
					if !bytes.Contains(req.Evidence[proofDir+"/retrieved_refs/q-001.json"], []byte("2401.00001")) {
						t.Fatal("missing citation delivery")
					}
					if !omit {
						p.QueryDispositions = []proof.QueryDisposition{{QueryID: "q-001", Disposition: "used_in_plan", CanonicalID: "arxiv:2401.00001v2"}}
					}
				}
				return novelty.Canonical(p)
			}
			m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
			if requests != 1 || turns != 2 {
				t.Fatal(requests, turns, err)
			}
			assertAbsent(t, token)
			if omit {
				if err == nil || !strings.Contains(err.Error(), "query_dispositions") {
					t.Fatal(err)
				}
				assertAbsent(t, r.Path(provenancePath), r.Path(auditPath))
				return
			}
			must(t, err)
			trace := artifact[proof.CitationsTrace](t, r, tracePath)
			if m.Status != proved || len(trace.Entries) != 1 || !trace.Entries[0].UsedInWinningProof || trace.Entries[0].Disposition != "used_in_winning_proof" {
				t.Fatal(m, trace)
			}
			assertEpochs(t, r, 1, 3)
			runCheck(t, r, 5, 0, "")
		})
	}
	p := testPlan("blueprint", testBranch("b01", testNode("base", "True")))
	if _, err := decodePlan(bytes.Replace(v3Bytes(t, p), []byte(`"query_dispositions":[],`), nil, 1), "blueprint", nil); err == nil {
		t.Fatal("missing mandatory array accepted")
	}
}

// Offline substitute for the kernel-only harvest step. Vendoring, receipt
// replay, index projection, graph checkpoints and terminal checks are real.
func fixtureVaultEntry(t *testing.T, r *runfixture.Run, c proof.VaultCandidate) proof.VaultEntry {
	t.Helper()
	idx := artifact[proof.VaultIndex](t, r, vaultPath)
	src := load(t, r.Path(branchDir(c.BranchID)+"/Solution/Vault/base.lean"))
	v := proof.VaultEntry{BranchID: c.BranchID, Slug: c.Slug, OriginalSlug: c.Slug, OriginalSHA256: digest(src), ExpectedTypeSHA256: digest(c.ExpectedType)}
	if len(idx.Entries) > 0 {
		v.Slug += "_" + v.OriginalSHA256[:8]
		src = bytes.ReplaceAll(src, []byte("Solution.Vault.base"), []byte("Solution.Vault."+v.Slug))
	}
	v.Decl, v.SourceSHA256 = "Solution.Vault."+v.Slug+".fact", digest(src)
	audit := verified(r)
	audit.SchemaVersion, audit.TargetDecl = "ar-v6.helper-audit.v1", v.Decl
	audit.ResolvedProofDecl, audit.ResolvedGoalDecl = v.Decl, "V6Expected"
	audit.SolutionFiles = []verifier.FileDigest{{Path: "Solution/Vault/" + v.Slug + ".lean", SHA256: v.SourceSHA256}}
	receipt := v3Bytes(t, proof.VaultReceipt{SchemaVersion: "ar.lemma_receipt.v1", ExpectedTypeSHA256: v.ExpectedTypeSHA256, Audit: audit})
	v.ReceiptSHA256 = digest(receipt)
	const dir = proofDir + "/lemma_vault/"
	must(t, os.MkdirAll(r.Path(dir+"receipts"), 0700))
	r.Put(t, dir+v.Slug+".lean", src)
	r.Put(t, dir+"receipts/"+v.Slug+"-"+v.SourceSHA256[:8]+".json", receipt)
	idx.Entries = append(idx.Entries, v)
	testkeys.Write(t, r.Path(vaultPath), idx)
	return v
}

func TestV4SameSlugVaultAcrossEpochs(t *testing.T) {
	t.Parallel()
	sameSlugVault(t, false)
}

func sameSlugVault(t *testing.T, host bool) {
	for _, partial := range []bool{false, true} {
		t.Run(fmt.Sprintf("partial=%v", partial), func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			r.P.BudgetCap.MaxWaves, r.P.BudgetCap.MaxWallMinutes = 2, 5
			admit(t, r)
			o := proofOptions(r, "")
			svc := testServices(t, r)
			watchGraph(t, r, &svc)
			if host {
				useHostTools(t, &o, &svc)
				svc.check, svc.screen = nil, nil
				svc.harvest = func(ctx context.Context, root string, budget *proof.Budget, c proof.VaultCandidate) (proof.VaultEntry, bool, error) {
					v, fresh, err := proof.HarvestVault(ctx, root, budget, c)
					if err != nil {
						t.Errorf("%s: %v", c.BranchID, err)
					}
					return v, fresh, err
				}
			} else {
				svc.harvest = func(_ context.Context, _ string, _ *proof.Budget, c proof.VaultCandidate) (proof.VaultEntry, bool, error) {
					return fixtureVaultEntry(t, r, c), true, nil
				}
			}
			const a = "import Challenge\nnamespace Solution.Vault.base\ntheorem fact : 1 = 1 := by rfl\nend Solution.Vault.base\n"
			b := "import Challenge\nnamespace Solution.Vault.base\nprivate theorem h : 2 = 2 := by rfl\ntheorem fact : 2 = 2 := by exact h\nend Solution.Vault.base\n"
			want := 2
			if partial {
				b = strings.Replace(b, "exact h", "sorry", 1)
				want = 1
			}
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				if req.Role == "critic" {
					return criticPASSReply(ctx, req)
				}
				if req.Role == "strategist" {
					return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "1 = 1")), testBranch("b02", testNode("base", "2 = 2"))))
				}
				var g GuardState
				if err := novelty.Decode(req.Evidence[guardPath], &g); err != nil {
					return nil, err
				}
				path := filepath.Join(req.RWDir, "Vault/base.lean")
				if g.WavesCompleted == 2 {
					if data, err := os.ReadFile(path); err != nil || string(data) != a {
						return nil, errors.New("canonical Vault module missing")
					}
					if !partial {
						slug := "base_" + digest([]byte(b))[:8]
						data, err := os.ReadFile(filepath.Join(req.RWDir, "Vault", slug+".lean"))
						if err != nil || !bytes.Contains(data, []byte("namespace Solution.Vault."+slug+"\n")) {
							return nil, errors.New("collision copy missing")
						}
					}
					return []byte(`{}`), nil
				}
				body := a
				if strings.Contains(req.RWDir, "/b02/") {
					body = b
				}
				if err := os.WriteFile(path, []byte(body), 0600); err != nil {
					return nil, err
				}
				return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte("import Solution.Vault.base\ntheorem pending : True := by sorry\n"), 0600)
			}
			m, err := runEngine(t.Context(), o, svc, time.Minute)
			if !errors.Is(err, ErrGuardStop) || m.WavesUsed != 2 {
				t.Fatal(m, err)
			}
			idx, err := proof.VerifyVault(r.Dir, r.P.ChallengeSHA256)
			must(t, err)
			if len(idx.Entries) != want || idx.Entries[0].BranchID != "b01" {
				t.Fatal(idx)
			}
			if got := load(t, r.Path(branchDir("b02")+"/.draft-2-base-"+digest([]byte(b))+".lean")); string(got) != b {
				t.Fatal("lost local draft")
			}
			assertEpochs(t, r, 2, 6)
			runCheck(t, r, 4, 0, "")
		})
	}
}

func useHostTools(t *testing.T, o *ProofOptions, svc *engineServices) {
	t.Helper()
	o.LeanRoot = os.Getenv("AR_V6_TEST_LEAN_ROOT")
	svc.budget = nil // production host-wide permits
	runners := filepath.Join(filepath.Dir(o.PolicyPath), "runners")
	must(t, os.Mkdir(runners, 0700))
	must(t, os.WriteFile(filepath.Join(runners, "ar-lean-lsp-bwrap.py"), load(t, "../../scripts/ar-lean-lsp-bwrap.py"), 0600))
}

// Like the real MCP proxy, hold both permits until Close, not just Dispatch.
type permitProxy struct {
	budget *proof.Budget
	lease  *proof.Permit
}

func (p *permitProxy) Dispatch(ctx context.Context, req proof.ToolRequest) (json.RawMessage, error) {
	if req.Tool != "lean_goal" {
		return nil, proof.ErrToolNotAllowed
	}
	var err error
	p.lease, err = p.budget.AcquireInteractive(ctx)
	return json.RawMessage(`{"structuredContent":{"goals":["n : Nat\n⊢ n = n"]}}`), err
}
func (p *permitProxy) PeakLeanProcesses() int { return 2 }
func (p *permitProxy) Close() error {
	if p.lease == nil {
		return nil
	}
	return p.lease.Close()
}

func TestV4ConcurrentPortfolioRPCs(t *testing.T) {
	t.Parallel()
	concurrentPortfolioRPCs(t, false)
}

func concurrentPortfolioRPCs(t *testing.T, host bool) {
	r := sample(t)
	moonshot(t, r)
	r.P.BudgetCap.MaxWaves = 1
	r.P.BudgetCap.MaxWallMinutes = 5
	admit(t, r)
	o := proofOptions(r, "")
	svc := testServices(t, r)
	limit := 20 * time.Second
	if host {
		limit = 2 * time.Minute
		useHostTools(t, &o, &svc)
	} else {
		svc.openRPC = func(opts proof.ToolProxyOptions) (turnProxy, error) {
			if opts.Budget != svc.budget || opts.Role != "formalizer" {
				return nil, proof.ErrInvalid
			}
			return &permitProxy{budget: opts.Budget}, nil
		}
	}
	ctx, cancel := context.WithTimeout(t.Context(), limit)
	defer cancel()
	first, second := make(chan struct{}), make(chan struct{})
	var calls atomic.Int32
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role == "critic" {
			return criticPASSReply(ctx, req)
		}
		if req.Role == "strategist" {
			return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("a", "True")), testBranch("b02", testNode("b", "True"))))
		}
		body := "import Challenge\nnamespace Solution.Main\ntheorem base (n : Nat) : n = n := by\n  sorry\nend Solution.Main\n"
		if err := os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(body), 0600); err != nil {
			return nil, err
		}
		leader := strings.Contains(req.RWDir, "/b01/")
		if !leader {
			select {
			case <-first:
			case <-ctx.Done():
				return nil, ctx.Err()
			}
		}
		c, err := net.Dial("unix", req.ToolSocket)
		if err != nil {
			return nil, err
		}
		defer c.Close()
		deadline, _ := ctx.Deadline()
		c.SetDeadline(deadline)
		if err := json.NewEncoder(c).Encode(proof.ToolRequest{Tool: "lean_goal", Arguments: map[string]any{"file_path": "Solution/Main.lean", "line": 4, "column": 3, "format": "text"}}); err != nil {
			return nil, err
		}
		var resp struct {
			Result json.RawMessage
			Error  string
		}
		var q splitRequest
		if err := json.NewDecoder(c).Decode(&resp); err != nil || resp.Error != "" || decodeGoal(resp.Result, &q) != nil || q.Goal != "n = n" {
			return nil, fmt.Errorf("Lean RPC: %v %s %s", err, resp.Error, resp.Result)
		}
		calls.Add(1)
		if leader {
			close(first)
			// b02 must get a real slice while b01's model is still idle.
			select {
			case <-second:
			case <-ctx.Done():
				return nil, ctx.Err()
			}
		} else {
			close(second)
		}
		return []byte(`{}`), nil
	}
	m, err := runEngine(ctx, o, svc, time.Minute)
	if !errors.Is(err, ErrGuardStop) || m.Status != barrier || calls.Load() != 2 {
		t.Fatal(m, err, calls.Load())
	}
	if peak := artifact[proof.ProofGraph](t, r, graphPath).MaxConcurrentLeanProcs; peak < 1 || peak > 2 {
		t.Fatal("interactive peak", peak)
	}
	assertEpochs(t, r, 1, 3)
	runCheck(t, r, 4, 0, "")
}

func TestV4KernelRejectionNotProgress(t *testing.T) {
	t.Parallel()
	for _, sandbox := range []bool{true, false} {
		t.Run(fmt.Sprintf("sandbox=%v", sandbox), func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			svc := testServices(t, r)
			events := watchGraph(t, r, &svc)
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				if req.Role == "critic" {
					return criticPASSReply(ctx, req)
				}
				if req.Role == "strategist" {
					return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("a", "True")), testBranch("b02", testNode("b", "True"))))
				}
				var g GuardState
				if err := novelty.Decode(req.Evidence[guardPath], &g); err != nil {
					return nil, err
				}
				body := "theorem task : True := by sorry\n"
				if strings.Contains(req.RWDir, "/b02/") {
					body += "theorem aux : True := by sorry\n"
					if g.WavesCompleted > 1 {
						body = "theorem task : True := by trivial\n"
					}
				}
				return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(body), 0600)
			}
			reject := errors.New("verifier rejected")
			svc.verify = func(context.Context, verifier.Options) (verifier.Receipt, error) {
				return verifier.Receipt{Status: "rejected", SandboxEnforced: sandbox, FailureCode: "STATEMENT_DRIFT", FailureDetail: "wrong target"}, reject
			}
			m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
			if !sandbox {
				if !errors.Is(err, reject) || slices.Contains(*events, "kernel_rejected:b02") {
					t.Fatal("sandbox failure treated as a branch miss", err, *events)
				}
				return
			}
			g := artifact[GuardState](t, r, guardPath)
			if !errors.Is(err, ErrGuardStop) || m.WavesUsed != 2 || g.BestSorryCount != 1 || g.ConsecutiveStallWaves != 1 || !slices.Contains(*events, "kernel_rejected:b02") || slices.Contains(*events, "reallocate:b02") {
				t.Fatal(m, err, g, *events)
			}
			runCheck(t, r, 4, 0, "")
		})
	}
}

// Exercise the real ledger, append/receipt APIs, branch pins, scheduler, seal
// and replay. Only the paid session, candidate generation and Lean are offline.
type fixtureLeafBatch struct {
	t             *testing.T
	r             *runfixture.Run
	mode          string
	calls, closes int
	intent        proof.ColabEgressRecord
}

func (p *fixtureLeafBatch) commit(rec proof.ColabEgressRecord, event string) {
	p.t.Helper()
	rec.TimestampUTC = timestamp()
	rec.EgressEventSHA256 = rec.EventDigest()
	must(p.t, proof.AppendColabEgress(p.r.Dir, rec))
	signedEvent(p.t, p.r, proof.RunLedgerEntry{Event: event, Epoch: rec.Epoch, Role: "leaf-prover", ControllerTabID: rec.SessionName, ArtifactSHA256: rec.EgressEventSHA256})
}

func (p *fixtureLeafBatch) Prove(_ context.Context, o proof.LeafVerifyOptions) (proof.LeafVerifyResult, error) {
	t, r, ob := p.t, p.r, o.Obligation
	p.calls++
	pin, err := proof.PinDir(r.Path(branchDir(ob.BranchID)))
	must(t, err)
	defer pin.Close()
	prior, err := pin.ReadFile(ob.SourceFile, maxSource)
	must(t, err)
	if p.closes != 0 || o.Budget == nil || o.Screen.RunRoot != r.Dir || o.ChallengeSHA256 != r.P.ChallengeSHA256 ||
		ob.BranchID != "b01" || ob.NodeID != "target" || ob.NodeRevision != 1 || ob.LeafDecl != "Solution.Main.reflexive" ||
		ob.SourceFile != "Solution/Main.lean" || ob.SourceSHA256 != digest(prior) || string(prior[ob.HoleStart:ob.HoleEnd]) != "sorry" ||
		ob.HeaderSource != leafPrelude+"theorem reflexive : ∀ n : Nat, n = n := by" || ob.GoalSHA256 != digest([]byte("∀ n : Nat, n = n")) ||
		len(o.CallID) != 32 || strings.Trim(o.CallID, "0123456789abcdef") != "" {
		t.Fatal("wrong obligation or authority", ob, o.CallID)
	}
	var result proof.LeafVerifyResult
	switch p.mode {
	case "budget":
		return result, proof.ErrColabBudget
	case "watchdog":
		return result, errors.Join(context.Canceled, proof.ErrColabBudget)
	case "busy":
		return result, proof.ErrColabBusy
	case "disallowed":
		return result, proof.ErrColabDisallowed
	}
	p.intent = proof.ColabEgressRecord{SchemaVersion: proof.ColabEgressSchema, Phase: "intent", RunID: r.P.RunID, Epoch: 1,
		SessionName: "ar-leaf-" + digest([]byte(r.P.RunID))[:8] + "-" + o.CallID[:8], CallID: o.CallID, BranchID: ob.BranchID,
		NodeID: ob.NodeID, NodeRevision: ob.NodeRevision, LeafDecl: ob.LeafDecl, GoalSHA256: ob.GoalSHA256,
		AllowColabProver: true, AuthorizationSource: "cli_flag", SanitizedOK: true, PromptSHA256: digest([]byte("sanitized")),
		WorkerScriptSHA256: proof.ColabWorkerScriptSHA256, ModelRepo: "Goedel-LM/Goedel-Prover-V2-8B",
		ModelRevisionSHA: "dfd02e6271a58375dfbf3ece0175277cf6b6a89a", GPU: "L4", EffectiveDtype: "fp8_per_tensor", TimestampUTC: timestamp()}
	must(t, proof.AppendColabEgress(r.Dir, p.intent))
	complete := p.intent
	complete.Phase, complete.CandidatesReturned, complete.CandidatesAttemptedCompile = "complete", 1, 1
	if p.mode == "miss" || p.mode == "barrier" {
		p.commit(complete, "open_prover_attempt")
		return result, nil
	}
	candidate := "intro n; rfl"
	assembled := []byte(string(prior[:ob.HoleStart]) + candidate + string(prior[ob.HoleEnd:]))
	a := proof.LeafAuditReceipt{SchemaVersion: proof.LeafAuditReceiptSchema, RunID: r.P.RunID, CallID: o.CallID, BranchID: ob.BranchID,
		NodeID: ob.NodeID, NodeRevision: ob.NodeRevision, LeafDecl: ob.LeafDecl, GoalSHA256: ob.GoalSHA256, CandidateSHA256: digest([]byte(candidate)),
		AssembledFile: ob.SourceFile, AssembledFileSHA256: digest(assembled), SorryBefore: 1, IsolatedPassed: true, AssembledPassed: true,
		Axioms: []string{}, ModelRepo: complete.ModelRepo, ModelRevisionSHA: complete.ModelRevisionSHA, GPU: complete.GPU,
		EffectiveDtype: complete.EffectiveDtype, VerifiedUTC: timestamp()}
	raw := v3Bytes(t, a)
	complete.CandidatesVerified, complete.SelectedCandidateIndex, complete.LocalAuditReceiptSHA256 = 1, &a.CandidateIndex, digest(raw)
	stage, err := proof.PinDir(r.Path(proofDir))
	must(t, err)
	defer stage.Close()
	must(t, stage.WriteImmutable("leaf_audits/"+digest(raw)+".json", raw))
	p.commit(complete, "open_prover_attempt")
	got, err := pin.ReadFile(ob.SourceFile, maxSource)
	must(t, err)
	if digest(got) != ob.SourceSHA256 {
		t.Fatal("branch changed before signed commitment")
	}
	must(t, pin.WriteAtomic(ob.SourceFile, assembled))
	result = proof.LeafVerifyResult{Receipt: a, InputSHA256: ob.SourceSHA256, AssembledSource: assembled, AssembledFileSHA256: digest(assembled), AttemptedCompile: true}
	if p.mode == "stale" {
		must(t, pin.WriteAtomic(ob.SourceFile, append(bytes.Clone(assembled), '\n')))
	}
	return result, nil
}

func (p *fixtureLeafBatch) Close() error {
	p.closes++
	if p.mode == "unconfirmed" {
		return errors.Join(proof.ErrColabBudget, proof.ErrOrphanSessionUnconfirmed)
	}
	i := p.intent
	if i.SessionName != "" {
		p.commit(proof.ColabEgressRecord{SchemaVersion: i.SchemaVersion, RunID: i.RunID, Epoch: i.Epoch, SessionName: i.SessionName,
			Phase: "session_settled", AllowColabProver: true, AuthorizationSource: i.AuthorizationSource, ModelRepo: i.ModelRepo,
			ModelRevisionSHA: i.ModelRevisionSHA, GPU: i.GPU, EffectiveDtype: i.EffectiveDtype, SessionStartedUTC: i.TimestampUTC,
			SessionStoppedUTC: i.TimestampUTC, ConservativeRateMCUPerHr: 3000, StartBalanceMCU: 120000, StopBalanceMCU: 119975, SessionCUMilli: 25}, "colab_session_settled")
	}
	return nil
}

func TestW2PortfolioLeafLifecycle(t *testing.T) {
	for _, mode := range []string{"win", "budget", "watchdog", "busy", "disallowed", "miss", "barrier", "unconfirmed", "stale", "no_opt_in", "init_failure"} {
		t.Run(mode, func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			opts := proofOptions(r, "")
			opts.AllowColabProver = mode != "no_opt_in"
			opts.PrivateHygieneHashesPath = filepath.Join(t.TempDir(), "denylist")
			must(t, os.WriteFile(opts.PrivateHygieneHashesPath, []byte(digest(nil)), 0600))
			if mode == "barrier" {
				opts.MaxWavesOverride = 1
			}
			batch := &fixtureLeafBatch{t: t, r: r, mode: mode}
			svc := testServices(t, r)
			svc.leaf = func(ctx context.Context, o proof.ColabOptions, runtime proof.ToolRuntime, hashes string) (waveLeafProver, error) {
				if o.Stage4Mode != portfolio || o.Epoch != 1 || !o.AllowColabProver || o.RunRoot != r.Dir || o.Authority.Policy.Digest() != r.K.P.Digest() || runtime.RunnerDir == "" || hashes != opts.PrivateHygieneHashesPath {
					t.Fatal("invalid batch configuration")
				}
				if mode == "init_failure" {
					return (*proof.LeafProver)(nil), proof.ErrColabPrivacy
				}
				return batch, nil
			}
			var turns atomic.Int32
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				switch req.Role {
				case "strategist":
					return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True"))))
				case "critic":
					return criticPASSReply(ctx, req)
				case "formalizer":
					src := solution
					if turns.Add(1) == 1 {
						src = strings.Replace(solution, "intro n; rfl", "sorry", 1)
					}
					return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(src), 0600)
				}
				return nil, errors.New("unexpected actor")
			}
			svc.verify = func(_ context.Context, _ verifier.Options) (verifier.Receipt, error) {
				if mode != "no_opt_in" && batch.closes != 1 {
					t.Fatal("kernel selection before batch teardown")
				}
				return verified(r), nil
			}
			m, err := runEngine(t.Context(), opts, svc, time.Minute)
			if mode == "init_failure" {
				if !errors.Is(err, proof.ErrColabPrivacy) || batch.calls != 0 || batch.closes != 0 {
					t.Fatal("failed constructor resumed compute", err)
				}
				assertAbsent(t, r.Path(provenancePath), r.Path(colabEgressPath))
				return
			}
			if batch.calls != batch.closes || batch.calls != 1 && mode != "no_opt_in" || batch.calls != 0 && mode == "no_opt_in" {
				t.Fatal("batch lifecycle", batch.calls, batch.closes, err)
			}
			if mode == "unconfirmed" || mode == "stale" {
				if mode == "unconfirmed" && !errors.Is(err, proof.ErrOrphanSessionUnconfirmed) || mode == "stale" && !errors.Is(err, errRotated) {
					t.Fatal("unsafe promotion", err)
				}
				assertAbsent(t, r.Path(provenancePath), r.Path(solutionDir))
				return
			}
			if mode == "barrier" {
				if !errors.Is(err, ErrGuardStop) || m.Status != barrier {
					t.Fatal(m, err)
				}
				runCheck(t, r, 4, 0, "")
			} else {
				must(t, err)
				if m.Status != proved || (turns.Load() == 1) != (mode == "win") {
					t.Fatal("cloud fallback or winner selection", m, turns.Load())
				}
				runCheck(t, r, 5, 0, "")
			}
			p, err := proof.VerifyProvenance(r.Dir, r.K.P)
			must(t, err)
			if !slices.Equal(proof.AvailablePCFamilies(r.K.P, p.ContributingFamilies), []string{"anthropic", "deepseek"}) || p.CriticReviewsSHA256 == "" || p.SchemaVersion != proof.ProofProvenanceSchema {
				t.Fatal("lost contributor or critic attribution", p)
			}
			if batch.intent.SessionName == "" {
				if len(p.OpenProverModels) != 0 || p.ColabEgressSHA256 != "" {
					t.Fatal("fabricated paid compute")
				}
				return
			}
			if len(p.OpenProverModels) != 1 || p.OpenProverModels[0].Calls != 1 || p.OpenProverModels[0].CumulativeCUMilli != 25 || (p.OpenProverModels[0].VerifiedLeaves == 1) != (mode == "win") {
				t.Fatal("wrong open-prover attribution", p.OpenProverModels)
			}
			if mode == "win" {
				binding := p.OpenProverModels[0].VerifiedLeafBindings[0]
				entries := engineLedger(t, r)
				i := slices.IndexFunc(entries, func(e proof.RunLedgerEntry) bool { return e.Event == "open_prover_attempt" })
				if i < 0 || i+1 >= len(entries) || binding.AssembledFileSHA256 != digest([]byte(solution)) || entries[i].ArtifactSHA256 != binding.EgressEventSHA256 || entries[i+1].Event != "colab_session_settled" {
					t.Fatal("unbound or out-of-order leaf")
				}
			}
		})
	}
}

func TestW2FrozenLeafObligation(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	e := reservedPortfolio(t, r)
	b := newBranch("b01")
	raw := load(t, "../../docs/plans/v050/fixtures/w2_stalled_leaf.json")
	var fixture struct {
		Source string `json:"lean_source"`
		Target string `json:"target_decl"`
	}
	must(t, json.Unmarshal(raw, &fixture))
	if digest(raw) != "9a9917e6bc16dba5f65f1305dcb9fd9c72ca3c958e65df87196a0ce50e975534" || digest([]byte(fixture.Source)) != "4ec87fc39dc6f2f60ad88eb999f960d15c3d6013de7ff181dd01fe292b81b38b" {
		t.Fatal("stalled leaf fixture drift")
	}
	const file = "Solution/Main.lean"
	must(t, e.pin.WriteAtomic(branchDir(b.id())+"/"+file, []byte(fixture.Source)))
	pin, err := proof.PinDir(r.Path(branchDir(b.id()) + "/Solution"))
	must(t, err)
	defer pin.Close()
	e.branchPins = map[string]*proof.PinnedDir{b.id(): pin}
	ref := proof.StatementRef{NodeID: "b01:" + file + "#" + fixture.Target, NodeRevision: 2, LeanStatementSHA256: "eed49b252e0d5ee6076ce4fb561628427350b38e80863a2782eb4dfd723a71d2"}
	must(t, proof.AppendFalsify(r.Dir, proof.SubLemmaScreenRecord{SchemaVersion: proof.SubLemmaScreenSchema, StatementRef: ref, BranchID: b.id(), Verdict: "inconclusive_unsupported", TimestampUTC: timestamp()}))
	result := &branchResult{files: map[string][]byte{file: []byte(fixture.Source)}}
	ob, err := e.nextLeaf(t.Context(), b, result)
	must(t, err)
	if ob == nil || ob.LeafDecl != fixture.Target || ob.NodeID != ref.NodeID || ob.NodeRevision != ref.NodeRevision || ob.GoalSHA256 != ref.LeanStatementSHA256 ||
		fixture.Source[ob.HoleStart:ob.HoleEnd] != "sorry" || !strings.HasSuffix(ob.HeaderSource, ":= by") || !strings.Contains(ob.HeaderSource, "theorem "+fixture.Target) {
		t.Fatal("frozen obligation not bound", ob)
	}
	must(t, pin.WriteAtomic("Main.lean", []byte(fixture.Source+"\n")))
	if _, err := e.nextLeaf(t.Context(), b, result); !errors.Is(err, errRotated) {
		t.Fatal("stale branch accepted", err)
	}
}

func TestW2InnerGoalAndExactSorryOffsets(t *testing.T) {
	src := "/- sorry /- sorry -/ -/\ntheorem t : True := by\n  · /- π -/ sorry -- sorry\n"
	offsets := sorryOffsets(src)
	if len(offsets) != 1 || offsets[3] != strings.Index(src, "sorry --") || sorryColumns(src)[3] != 13 {
		t.Fatal(offsets, sorryColumns(src))
	}
	h, sha := isolatedGoal("exampleGoal", &splitRequest{Hypotheses: []string{"n : ℕ", "hn : 0 < n"}, Goal: "n ≠ 0"})
	if h != leafPrelude+"theorem exampleGoal (n : ℕ) (hn : 0 < n) : n ≠ 0 := by" || sha != digest([]byte("∀ (n : ℕ), (0 < n) → n ≠ 0")) {
		t.Fatal(h, sha)
	}
}

func TestV4SimultaneousWinnersAndEditDuringVerify(t *testing.T) {
	t.Parallel()
	for _, change := range []bool{false, true} {
		t.Run(fmt.Sprintf("edit=%v", change), func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			svc := testServices(t, r)
			second := make(chan struct{})
			var retired atomic.Int32
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				if req.Role == "critic" {
					return criticPASSReply(ctx, req)
				}
				if req.Role == "strategist" {
					return novelty.Canonical(testPlan("blueprint", testBranch("b02", testNode("base", "True")), testBranch("b01", testNode("base", "True"))))
				}
				defer retired.Add(1)
				if strings.Contains(req.RWDir, "/b02/") {
					defer close(second)
					return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution+"-- branch two\n"), 0600)
				}
				select {
				case <-second:
				case <-ctx.Done():
					return nil, ctx.Err()
				}
				return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
			}
			var calls int
			svc.verify = func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
				calls++
				if retired.Load() != 2 || string(load(t, filepath.Join(o.SolutionPath, "Main.lean"))) != solution {
					t.Fatal("nondeterministic or unfrozen winner")
				}
				if change {
					path := branchDir("b01") + "/Solution/Main.lean"
					r.Put(t, path, []byte(solution+"-- changed"))
					r.Put(t, path, []byte(solution))
				}
				return verified(r), nil
			}
			m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
			if calls != 1 {
				t.Fatal(calls, err)
			}
			if change {
				if !errors.Is(err, errRotated) {
					t.Fatal("edit/revert accepted", m, err)
				}
				assertAbsent(t, r.Path(provenancePath), r.Path(auditPath))
				return
			}
			must(t, err)
			if m.Status != proved || !reflect.DeepEqual(m, artifact[RunMeta](t, r, metaPath)) || string(load(t, r.Path(mainPath))) != solution {
				t.Fatal(m)
			}
			assertEpochs(t, r, 1, 3)
			runCheck(t, r, 5, 0, "")
		})
	}
}

func TestV4CriticalPruneReleasesReplacementBeforeLaunch(t *testing.T) {
	t.Parallel()
	r := sample(t)
	r.P.ProverFamily, r.P.ProverModel, r.P.ReviewerFamily = "openai", "gpt-6.3-astra-persistent", "google"
	r.Rebind(t)
	moonshot(t, r)
	r.P.BudgetCap.MaxWaves = 1
	admit(t, r)
	svc := testServices(t, r)
	events := watchGraph(t, r, &svc)
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role == "critic" {
			return criticPASSReply(ctx, req)
		}
		if req.Role == "strategist" {
			if req.Family != "google" {
				return nil, errors.New("wrong Strategist family")
			}
			if strings.Contains(req.Task, `"mode":"replacement"`) {
				if !strings.Contains(req.Task, `"available_ids":["b02"]`) {
					return nil, errors.New("not a single replacement slot")
				}
				return novelty.Canonical(testPlan("replacement", testBranch("b02", testNode("ok", "1 = 1"))))
			}
			return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("bad", "∀ (x : ℕ), x < 0"))))
		}
		if !strings.HasSuffix(req.RWDir, "/b02/Solution") || req.Family != "openai" || !bytes.Contains(req.Evidence[obstructionPath], []byte("critical_node_falsified")) {
			return nil, errors.New("refuted branch reached Formalizer")
		}
		return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
	}
	o := proofOptions(r, "")
	o.StrategistFamily = "google"
	m, err := runEngine(t.Context(), o, svc, time.Minute)
	must(t, err)
	if m.Status != proved || !slices.Equal(m.ContributingFamilies, []string{"google", "openai"}) || !slices.Contains(*events, "pruned:b01:critical_node_falsified") {
		t.Fatal(m, *events)
	}
	assertAbsent(t, r.Path(branchDir("b01")))
	assertEpochs(t, r, 1, 3)
	runCheck(t, r, 5, 0, "")
	if clean := proof.AvailablePCFamilies(r.K.P, m.ContributingFamilies); !slices.Equal(clean, []string{"anthropic", "deepseek"}) {
		t.Fatal("live MOONSHOT consumed PC independence", clean)
	}
}

func TestV4WallDuringRepairRetainsScannedProgress(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	svc := testServices(t, r)
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role == "critic" {
			return criticPASSReply(ctx, req)
		}
		if req.Role == "strategist" {
			return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True"))))
		}
		return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte("theorem base : True := by sorry\n"), 0600)
	}
	svc.repair = func(ctx context.Context, _ proof.BranchRepairOptions) (proof.BranchRepairResult, error) {
		<-ctx.Done()
		return proof.BranchRepairResult{}, ctx.Err()
	}
	m, err := runEngine(t.Context(), proofOptions(r, ""), svc, 3*time.Second)
	if !errors.Is(err, ErrGuardStop) || m.Status != barrier || m.WavesUsed != 1 {
		t.Fatal(m, err)
	}
	g := artifact[GuardState](t, r, guardPath)
	if g.BestSorryCount != 1 || g.ConsecutiveStallWaves != 0 {
		t.Fatal("lost last screened attempt at wall", g)
	}
	runCheck(t, r, 5, 5, "")
}

func TestV4LastFrozenAttemptHasNoFurtherModelCompute(t *testing.T) {
	r := sample(t)
	r.P.BudgetCap = admission.BudgetCap{MaxWallMinutes: 8, MaxWaves: 1, StallWaves: 1}
	admit(t, r)
	svc := testServices(t, r)
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if err := os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600); err != nil {
			return nil, err
		}
		<-ctx.Done()
		return nil, ctx.Err()
	}
	o := proofOptions(r, "")
	o.FastPassMinutes = 1
	m, err := runEngine(t.Context(), o, svc, time.Second)
	must(t, err)
	if m.Status != proved || m.WallMinutes > r.P.BudgetCap.MaxWallMinutes {
		t.Fatal(m)
	}
	assertEpochs(t, r, 1, 1)
	runCheck(t, r, 5, 0, "")
}

func TestV4ModeAndFreshnessPreflight(t *testing.T) {
	r := sample(t)
	admit(t, r)
	o := proofOptions(r, "")
	o.StrategistFamily = "openai"
	if _, err := ProofRun(t.Context(), o); err == nil || !strings.Contains(err.Error(), "family") {
		t.Fatal(err)
	}
	assertAbsent(t, r.Path(proofDir))
	o.StrategistFamily = ""
	r.R.ExecutedAt = time.Now().Add(-25 * time.Hour).UTC().Format(time.RFC3339)
	r.SignReceipt(t)
	_, err := admission.Admit(r.Dir, r.K.Config.PolicyPath)
	must(t, err)
	if _, err := ProofRun(t.Context(), o); err == nil {
		t.Fatal("stale falsification authorized launch")
	}
	assertAbsent(t, r.Path(proofDir))
}

func reservedPortfolio(t *testing.T, r *runfixture.Run) *proofEngine {
	t.Helper()
	root, err := openDir(r.Dir)
	must(t, err)
	t.Cleanup(func() { must(t, root.Close()) })
	run := &run{root: root, policyPath: r.K.Config.PolicyPath}
	must(t, run.liveAdmission(t.Context()))
	run.lease, err = proof.AcquireRunMutationExclusive(r.Dir)
	must(t, err)
	t.Cleanup(func() { _ = run.lease.Close() })
	e, err := run.newProofEngine(proofOptions(r, ""), testServices(t, r), time.Minute)
	must(t, err)
	e.pin, err = proof.PinDir(r.Dir)
	must(t, err)
	t.Cleanup(func() { must(t, e.pin.Close()) })
	e.leaseInfo, err = inspect(root, proofDir+"/.run_mutation.lock")
	must(t, err)
	must(t, e.bootstrap())
	must(t, e.reserveEpoch())
	return e
}

func releasePortfolioLease(t *testing.T, e *proofEngine) {
	t.Helper()
	if err := e.lease.Close(); err != nil && !errors.Is(err, os.ErrClosed) {
		t.Fatal(err)
	}
}

func TestCriticRunnerOutcomeRequiresRetirement(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	e := reservedPortfolio(t, r)
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	request := runnerRequest{Family: "openai", Role: "critic"}
	e.tools.actor = func(_ context.Context, req runnerRequest) ([]byte, error) {
		if req.Model != "gpt-6.3-astra" || req.ToolSocket != "" || req.RWDir != "" {
			t.Fatal(req)
		}
		return nil, context.DeadlineExceeded
	}
	out, err := e.callRunnerWithOutcome(ctx, request)
	if !errors.Is(err, context.DeadlineExceeded) || !out.Launched || !out.Retired || out.TabID == "" {
		t.Fatal("retired timeout", out, err)
	}
	entries := engineLedger(t, r)
	if last := entries[len(entries)-1]; last.Event != "worker_retired" || last.ControllerTabID != out.TabID {
		t.Fatal("lost runner identity", last)
	}
	request.ToolSocket = "ar-tools.sock"
	out, err = e.callRunnerWithOutcome(ctx, request)
	if err == nil || out.Launched || out.Retired {
		t.Fatal("critic was granted tools", out)
	}
	request.ToolSocket = ""
	e.tools.actor = nil
	e.tools.retire = func(string) error { return errors.New("unconfirmed") }
	out, err = e.callRunnerWithOutcome(ctx, request)
	if err == nil || !out.Launched || out.Retired || out.TabID == "" {
		t.Fatal("unconfirmed retirement hidden", out, err)
	}
	state, err := replayLedger(engineLedger(t, r))
	must(t, err)
	if state.pending[out.TabID].Role != "critic" {
		t.Fatal("lost pending critic")
	}
}

func TestPipelineCheckColabAuthorization(t *testing.T) {
	yes, no := true, false
	for _, tc := range []struct {
		name           string
		private, allow *bool
		source         string
		want           int
	}{
		{"explicit-deny", nil, &no, "cli_flag", 4}, {"private-cli", &yes, nil, "cli_flag", 4},
		{"private-opt-in", &yes, &yes, "intake_opt_in", 0}, {"false-source", nil, nil, "intake_opt_in", 4},
		{"opt-in-mislabeled", nil, &yes, "cli_flag", 4}, {"ordinary-cli", nil, nil, "cli_flag", 0},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := sample(t)
			r.P.PrivateSource, r.P.AllowColabProver = tc.private, tc.allow
			moonshot(t, r)
			t.Run("seal", func(t *testing.T) {
				e := reservedPortfolio(t, r)
				rec := proof.ColabEgressRecord{SchemaVersion: proof.ColabEgressSchema, Phase: "session_settled", RunID: r.P.RunID, Epoch: 1, SessionName: "ar-leaf-run00001-call0001",
					AllowColabProver: true, AuthorizationSource: tc.source, ModelRepo: "Goedel-LM/Goedel-Prover-V2-8B", ModelRevisionSHA: "dfd02e6271a58375dfbf3ece0175277cf6b6a89a",
					GPU: "L4", EffectiveDtype: "uninitialized", SessionStartedUTC: "2026-12-01T00:00:00Z", SessionStoppedUTC: "2026-12-01T00:00:01Z",
					ElapsedSec: 1, ConservativeRateMCUPerHr: 3000, SessionCUMilli: 1, TimestampUTC: timestamp()}
				rec.EgressEventSHA256 = rec.EventDigest()
				r.Put(t, proofDir+"/colab_egress.jsonl", append(v3Bytes(t, rec), '\n'))
				must(t, e.appendEvent(proof.RunLedgerEntry{Event: "colab_session_settled", Epoch: 1, ControllerTabID: rec.SessionName, Role: "leaf-prover", ArtifactSHA256: rec.EgressEventSHA256}))
				must(t, e.appendEvent(proof.RunLedgerEntry{Event: "recovery_interrupted", Epoch: 1}))
				e.guard.Status, e.graph.Nodes[0].Status = interrupted, interrupted
				must(t, e.checkpoint(interrupted))
				m := e.metaFor(interrupted, 0)
				must(t, e.writeJSON(guardPath, e.guard))
				must(t, e.writeJSON(metaPath, m))
				p := e.provenance(m)
				p.OpenProverModels = []proof.OpenProverAttribution{{ModelID: rec.ModelRepo, ModelRevisionSHA: rec.ModelRevisionSHA, GPU: rec.GPU, EffectiveDtype: rec.EffectiveDtype, CumulativeCUMilli: 1, CumulativeCU: 0.001}}
				must(t, e.lease.SealStoppedRun(e.auth, p))
			})
			_, err := proof.VerifyProvenance(r.Dir, r.K.P)
			must(t, err)
			runCheck(t, r, 4, tc.want, "")
		})
	}
}

func signedEvent(t testing.TB, r *runfixture.Run, entry proof.RunLedgerEntry) {
	t.Helper()
	entry.RunID = r.P.RunID
	_, err := proof.AppendRunLedger(r.Dir, proof.Authority{TrustDir: filepath.Dir(r.K.Config.PolicyPath), Policy: r.K.P}, entry)
	must(t, err)
}

func TestV4RecoverPreProofOnlySignedOpenTabs(t *testing.T) {
	r := sample(t)
	r.P.ProverFamily, r.P.ProverModel, r.P.ReviewerFamily = "openai", "gpt-6.3-astra-persistent", "google"
	r.Rebind(t)
	moonshot(t, r)
	lock, err := proof.AcquireRunMutationExclusive(r.Dir)
	must(t, err)
	must(t, proof.InitProofLogs(r.Dir))
	must(t, proof.InitVault(r.Dir))
	for _, f := range []string{"openai", "google"} {
		signedEvent(t, r, proof.RunLedgerEntry{Event: "contributor_enrolled", Family: f})
	}
	signedEvent(t, r, proof.RunLedgerEntry{Event: "epoch_reserved", Epoch: 1})
	first := proof.RunLedgerEntry{Event: "worker_launched", ControllerTabID: "ar-proof-closed", Family: "google", Role: "strategist", Epoch: 1}
	signedEvent(t, r, first)
	first.Event = "worker_retired"
	signedEvent(t, r, first)
	signedEvent(t, r, proof.RunLedgerEntry{Event: "epoch_reserved", Epoch: 2})
	signedEvent(t, r, proof.RunLedgerEntry{Event: "worker_launched", ControllerTabID: "ar-proof-open", Family: "openai", Role: "formalizer", Epoch: 2})
	testkeys.Write(t, r.Path(guardPath), GuardState{WavesCompleted: 1, BestSorryCount: 7})
	r.Put(t, proofDir+"/.strategist_token", []byte("orphan"))
	must(t, lock.Close())
	before := load(t, r.Path(ledgerPath))
	svc := testServices(t, r)
	var retired []string
	svc.retire = func(id string) error { retired = append(retired, id); return nil }
	o := proofOptions(r, "")
	o.Recover = true
	m, err := runEngine(t.Context(), o, svc, time.Minute)
	must(t, err)
	if m.Status != interrupted || !slices.Equal(m.ContributingFamilies, []string{"google", "openai"}) || m.StrategistFamily != "google" || m.WavesUsed != 2 || !slices.Equal(retired, []string{"ar-proof-open"}) {
		t.Fatal(m, retired)
	}
	assertAbsent(t, r.Path(auditPath), r.Path(solutionDir), r.Path(proofDir+"/.strategist_token"))
	g := artifact[GuardState](t, r, guardPath)
	if g.Status != interrupted || g.BestSorryCount != 7 || g.WavesCompleted != 2 {
		t.Fatal(g)
	}
	entries := engineLedger(t, r)
	after := load(t, r.Path(ledgerPath))
	if !bytes.HasPrefix(after, before) || entries[len(entries)-1].Event != "recovery_interrupted" {
		t.Fatal("recovery lost ledger or status")
	}
	runCheck(t, r, 5, 5, "")
	again, err := runEngine(t.Context(), o, svc, time.Minute)
	must(t, err)
	if !reflect.DeepEqual(again, m) || len(retired) != 1 || !bytes.Equal(after, load(t, r.Path(ledgerPath))) {
		t.Fatal("repeated recovery")
	}
	o.Recover = false
	if _, err := runEngine(t.Context(), o, svc, time.Minute); err == nil {
		t.Fatal("reset epoch budget on interrupted run")
	}
}

func TestV4RecoverAfterKernelPassBeforeFirstCommit(t *testing.T) {
	r := sample(t)
	admit(t, r)
	svc := testServices(t, r)
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
	}
	crash := errors.New("crash before generation publication")
	svc.published = func(event string) error {
		if event == "kernel_pass:fast_pass" {
			return crash
		}
		return nil
	}
	o := proofOptions(r, "")
	if _, err := runEngine(t.Context(), o, svc, time.Minute); !errors.Is(err, crash) {
		t.Fatal("kernel boundary not reached", err)
	}
	assertAbsent(t, r.Path(auditPath), r.Path(solutionDir), r.Path(provenancePath))
	o.Recover = true
	m, err := ProofRun(t.Context(), o)
	must(t, err)
	if m.Status != interrupted || m.WavesUsed != 1 || m.Stage4Mode != fastPass {
		t.Fatal(m)
	}
	assertEpochs(t, r, 1, 1)
	runCheck(t, r, 5, 5, "")
}

var generationPaths = []string{auditPath, metaPath, guardPath, graphPath, simplifyPath, proofDir + "/simplify_state.json", provenancePath, mainPath}

func generationHashes(t testing.TB, r *runfixture.Run) map[string]string {
	t.Helper()
	out := map[string]string{}
	for _, name := range generationPaths {
		out[name] = digest(load(t, r.Path(name)))
	}
	return out
}

// Reproduce the durable prepared boundary of commit.go, including a parked
// Solution and a partial metadata swap. Use a second real signed generation
// to build the staged manifest; no unsigned shortcut to recovery is involved.
func prepareInterruptedPolish(t *testing.T, r *runfixture.Run) {
	t.Helper()
	other := *r
	other.Dir = t.TempDir()
	must(t, os.CopyFS(other.Dir, os.DirFS(r.Dir)))
	graph := artifact[proof.ProofGraph](t, r, graphPath)
	graph.GraphVersion++
	graph.CheckpointEvent = "simplify_commit"
	meta := artifact[RunMeta](t, r, metaPath)
	guard := artifact[GuardState](t, r, guardPath)
	g, err := generationFor(meta, guard, graph, map[string][]byte{"Solution/Main.lean": []byte(solution)}, load(t, r.Path(auditPath)), r.P.RunID, r.P.ChallengeSHA256)
	must(t, err)
	must(t, proof.CommitGeneration(other.Dir, proof.Authority{TrustDir: filepath.Dir(r.K.Config.PolicyPath), Policy: r.K.P}, g))
	const prev = proofDir + "/.commit_prev/"
	const staged = proofDir + "/.commit_staged/"
	manifest := func(dir, name string, source *runfixture.Run) string {
		must(t, os.MkdirAll(r.Path(dir), 0700))
		files := map[string]string{}
		for _, path := range generationPaths {
			base := strings.TrimPrefix(path, proofDir+"/")
			if path == auditPath {
				base = filepath.Base(path)
			}
			raw := load(t, source.Path(path))
			files[base] = digest(raw)
			if path == mainPath {
				continue
			}
			r.Put(t, dir+base, raw)
		}
		raw := v3Bytes(t, files)
		r.Put(t, dir+name, raw)
		return digest(raw)
	}
	old := manifest(prev, "prev_manifest.json", r)
	next := manifest(staged, "staged_manifest.json", &other)
	testkeys.Write(t, r.Path(proofDir+"/.commit_journal.json"), map[string]any{"phase": "prepared", "has_prev_generation": true, "prev_manifest_sha256": old, "staged_manifest_sha256": next})
	must(t, os.Rename(r.Path(solutionDir), r.Path(prev+"Solution")))
	must(t, os.Rename(other.Path(solutionDir), r.Path(solutionDir)))
	for _, path := range []string{auditPath, metaPath, guardPath, graphPath} {
		must(t, os.Rename(r.Path(staged+filepath.Base(path)), r.Path(path)))
	}
}

func TestV4RecoverPostBaselinePreservesGeneration(t *testing.T) {
	for _, phase := range []string{"tier1", "tier2", "prepared"} {
		t.Run(phase, func(t *testing.T) {
			r := familyFixture(t, admission.Moonshot, "openai", "google")
			baseline := artifact[RunMeta](t, r, metaPath)
			testkeys.Write(t, r.Path(proofDir+"/simplify_state.json"), proof.SimplifyState{SchemaVersion: proof.SimplifyStateSchema, Status: "pending", Attempted: true})
			before := generationHashes(t, r)
			signedEvent(t, r, proof.RunLedgerEntry{Event: "simplify_launch", Role: "compressor"})
			if phase != "tier1" {
				signedEvent(t, r, proof.RunLedgerEntry{Event: "simplify_launch", Role: "simplify-editor", Family: "openai", ControllerTabID: "simplify-private"})
			}
			if phase == "prepared" {
				prepareInterruptedPolish(t, r)
				runCheck(t, r, 5, 4, "")
			}
			prefix := load(t, r.Path(ledgerPath))
			svc := testServices(t, r)
			var retired []string
			svc.retire = func(id string) error { retired = append(retired, id); return nil }
			o := proofOptions(r, "")
			o.Recover = true
			m, err := runEngine(t.Context(), o, svc, time.Minute)
			must(t, err)
			if !reflect.DeepEqual(m, baseline) || !reflect.DeepEqual(before, generationHashes(t, r)) || m.Status != proved {
				t.Fatal("lost Generation X", m)
			}
			if phase == "tier1" && len(retired) != 0 || phase != "tier1" && !slices.Equal(retired, []string{"simplify-private"}) {
				t.Fatal("wrong recovery tab", retired)
			}
			entries := engineLedger(t, r)
			if !bytes.HasPrefix(load(t, r.Path(ledgerPath)), prefix) || entries[len(entries)-1].Event != "recovery_preserved_proved" {
				t.Fatal("lost signed ledger suffix")
			}
			if phase == "prepared" && !slices.ContainsFunc(entries, func(v proof.RunLedgerEntry) bool { return v.Event == "simplify_rollback" }) {
				t.Fatal("missing signed rollback")
			}
			assertAbsent(t, r.Path(proofDir+"/.commit_journal.json"), r.Path(proofDir+"/.commit_staged"), r.Path(proofDir+"/.commit_prev"))
			runCheck(t, r, 5, 0, "")
			if _, err := runEngine(t.Context(), o, svc, time.Minute); err != nil || len(engineLedger(t, r)) != len(entries) {
				t.Fatal("recovery repeated compute or retirement", err)
			}
		})
	}
}

func TestV4RecoveryRejectsUnverifiedLedgerBeforeRetirement(t *testing.T) {
	r := proofFixture(t)
	admit(t, r)
	before := generationHashes(t, r)
	line := proof.RunLedgerEntry{SchemaVersion: proof.RunLedgerSchema, RunID: r.P.RunID, Event: "worker_launched", Family: r.P.ProverFamily, ControllerTabID: "untrusted"}
	r.Put(t, ledgerPath, append(append(load(t, r.Path(ledgerPath)), v3Bytes(t, line)...), '\n'))
	o := proofOptions(r, "")
	o.Recover = true
	svc := testServices(t, r)
	svc.retire = func(string) error { t.Fatal("retired a forged tab"); return nil }
	if _, err := runEngine(t.Context(), o, svc, time.Minute); err == nil || !reflect.DeepEqual(before, generationHashes(t, r)) {
		t.Fatal("invalid ledger repaired", err)
	}
}

func rebindProof(t testing.TB, r *runfixture.Run, modify func(*proof.ProofProvenance)) {
	t.Helper()
	// Archival fixture builders provide their signing authority only at rebind.
	pending := proofDir + "/pending-test-envelope.json"
	if _, err := os.Stat(r.Path(pending)); err == nil {
		e := artifact[proof.KernelReplayEnvelope](t, r, pending)
		e.Signature = v3Sign(t, r, novelty.V4KernelReplay, e.Receipt)
		must(t, os.MkdirAll(r.Path(proofDir+"/replay_receipts"), 0700))
		testkeys.Write(t, r.Path(proofDir+"/replay_receipts/"+e.Receipt.SHA256()+".json"), e)
		must(t, os.Remove(r.Path(pending)))
	}
	env := artifact[proof.ProofEnvelope](t, r, provenancePath)
	modify(&env.Provenance)
	env.Signature = v3Sign(t, r, novelty.V4ProofMeta, env.Provenance)
	testkeys.Write(t, r.Path(provenancePath), env)
}
