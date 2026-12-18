package pipeline

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"io/fs"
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

func fixtureCheck(_ context.Context, root, branch string, s proof.SubLemmaCheckSpec) (proof.SubLemmaScreenRecord, error) {
	ir, err := proof.TranslateSubLemma(s)
	if err != nil {
		return proof.SubLemmaScreenRecord{}, err
	}
	r := proof.SubLemmaScreenRecord{SchemaVersion: proof.SubLemmaScreenSchema, StatementRef: s.StatementRef, BranchID: branch, Verdict: "survived", SolverBackend: "finite_grid", SandboxEnforced: true, IRSHA256: ir.SHA256(), EvaluatedFeasiblePoints: 1, TimestampUTC: timestamp()}
	if s.LeanStatement == "∀ (x : ℕ), x < 0" {
		r.Witness = map[string]string{"x": "1"}
		r.Verdict, r.WitnessReplayed = "falsified", true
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
	return engineServices{budget: budget, screen: fixtureScreen, check: fixtureCheck,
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
		if entry.Event == "worker_launched" {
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
		if !slices.Equal(hintIDs(delivered), []string{"h1"}) || !slices.Equal(hintIDs(delivered), artifact[[]string](t, r, fastPassHints)) {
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

func TestV4EpochReservationAndFastPassTimeout(t *testing.T) {
	r := sample(t)
	r.P.BudgetCap = admission.BudgetCap{MaxWallMinutes: 8, MaxWaves: 2, StallWaves: 1}
	admit(t, r)
	svc := testServices(t, r)
	var timedOut atomic.Bool
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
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
	for _, empty := range []bool{false, true} {
		t.Run(fmt.Sprintf("empty=%v", empty), func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			svc := testServices(t, r)
			events := watchGraph(t, r, &svc)
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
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
	r := sample(t)
	moonshot(t, r)
	svc := testServices(t, r)
	events := watchGraph(t, r, &svc)
	splits := 0
	var turns atomic.Int32
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role == "formalizer" {
			n := turns.Add(1)
			name := "base"
			if n == 2 {
				name = "left"
			}
			if got := bytes.Count(req.Evidence[falsifyPath], []byte{'\n'}); got != int(n*2-1) {
				return nil, fmt.Errorf("resumed before child screening: %d", got)
			}
			body := "namespace Solution.Main\nlemma " + name + " : 1 = 1 := by sorry\nend Solution.Main\n"
			return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(body), 0600)
		}
		if strings.Contains(req.Task, `"mode":"split_sorry"`) {
			splits++
			if !strings.Contains(req.Task, `"plain_goal":"1 = 1"`) || !strings.Contains(req.Task, `"local_hypotheses":["n : Nat"]`) || !bytes.Contains(req.Evidence[vaultPath], []byte("entries")) {
				t.Fatal("missing recursive evidence", req.Task)
			}
			children := testChildren("base", 2, "left", "right")
			if splits == 2 {
				children = testChildren("left", 3, "ll", "lr")
				refuted := testNode("ll", "∀ (x : ℕ), x < 0")
				refuted.ParentNodeID, refuted.Depth = "left", 3
				children[0] = refuted
			}
			return novelty.Canonical(testPlan("split_sorry", testBranch("b01", children...)))
		}
		if splits == 1 {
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
	if !errors.Is(err, ErrGuardStop) || m.Status != barrier || splits != 2 || turns.Load() != 2 {
		t.Fatal(m, err, splits, turns.Load())
	}
	assertEpochs(t, r, 2, 6)
	g := artifact[proof.ProofGraph](t, r, graphPath)
	if !slices.Equal(graphNode(&g, "b01:base").Deps, []string{"b01:left", "b01:right"}) || !slices.Equal(graphNode(&g, "b01:left").Deps, []string{"b01:ll", "b01:lr"}) || graphNode(&g, "b01:ll").Status != "falsified" || !slices.Contains(*events, "pruned:b01:recursive_child_falsified") {
		t.Fatal(g, *events)
	}
	if bytes.Count(load(t, r.Path(falsifyPath)), []byte{'\n'}) != 5 {
		t.Fatal("did not screen every split node exactly once")
	}
	runCheck(t, r, 5, 5, "")
}

func TestV4UnscreenedHelperEditCannotReachBatch(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	svc := testServices(t, r)
	const wrong = "∀ (x : ℕ), x < 0"
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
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
		_, err = fixtureCheck(ctx, o.RunRoot, o.BranchID, spec)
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

func TestV4StrategistTokenAndMandatoryQueryDispositions(t *testing.T) {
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

func TestV4SimultaneousWinnersAndEditDuringVerify(t *testing.T) {
	for _, change := range []bool{false, true} {
		t.Run(fmt.Sprintf("edit=%v", change), func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			svc := testServices(t, r)
			second := make(chan struct{})
			var retired atomic.Int32
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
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
	r := sample(t)
	r.P.ProverFamily, r.P.ProverModel, r.P.ReviewerFamily = "openai", "gpt-6.3-astra-persistent", "google"
	r.Rebind(t)
	moonshot(t, r)
	r.P.BudgetCap.MaxWaves = 1
	admit(t, r)
	svc := testServices(t, r)
	events := watchGraph(t, r, &svc)
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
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
	assertPCBlocked(t, r)
}

func TestV4WallDuringRepairRetainsScannedProgress(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	svc := testServices(t, r)
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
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
	env := artifact[proof.ProofEnvelope](t, r, provenancePath)
	modify(&env.Provenance)
	env.Signature = v3Sign(t, r, novelty.V4ProofMeta, env.Provenance)
	testkeys.Write(t, r.Path(provenancePath), env)
}
