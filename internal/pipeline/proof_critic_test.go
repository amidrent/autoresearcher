package pipeline

import (
	"context"
	"crypto/ed25519"
	"errors"
	"io"
	"net/http"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
)

type criticTestReply struct {
	Verdict  string                `json:"verdict"`
	Findings []proof.CriticFinding `json:"findings"`
}

func criticReplyJSON(t testing.TB, verdict string, findings ...proof.CriticFinding) []byte {
	t.Helper()
	if findings == nil {
		findings = []proof.CriticFinding{}
	}
	raw, err := novelty.Canonical(criticTestReply{Verdict: verdict, Findings: findings})
	must(t, err)
	return raw
}

func mustCriticReview(t testing.TB, raw []byte) proof.CriticReviewRecord {
	t.Helper()
	var record proof.CriticReviewRecord
	must(t, proof.Decode(raw, &record))
	return record
}

func TestProofCriticFastPassWritesNoCriticArtifacts(t *testing.T) {
	r := sample(t)
	admit(t, r)
	svc := testServices(t, r)
	criticCalls := 0
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role == "critic" {
			criticCalls++
			return criticPASSReply(ctx, req)
		}
		if req.Role != "formalizer" || req.Family != r.P.ProverFamily {
			return nil, errors.New("unexpected Fast Pass role")
		}
		return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
	}
	m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
	must(t, err)
	if m.Status != proved || m.Stage4Mode != fastPass || criticCalls != 0 {
		t.Fatal(m, criticCalls)
	}
	assertAbsent(t, r.Path(criticReviewDir), r.Path(candidateBlueprintPath), r.Path(proofDir+"/colab_egress.jsonl"), r.Path(proofDir+"/leaf_audits"))
	p, err := proof.VerifyProvenance(r.Dir, r.K.P)
	must(t, err)
	if p.CriticReviewsSHA256 != "" || len(p.OpenProverModels) != 0 || p.ColabEgressSHA256 != "" {
		t.Fatal("Fast Pass published portfolio provenance", p)
	}
	runCheck(t, r, 5, 0, "")
}

func TestProofCriticRevisionR0ToR1NonFallback(t *testing.T) {
	for _, verdict := range []string{"REVISE_SKETCH", "CONDITION_DEFECT"} {
		t.Run(verdict, func(t *testing.T) {
			t.Parallel()
			r := sample(t)
			moonshot(t, r)
			admit(t, r)
			svc := testServices(t, r)
			var strategistCalls, criticCalls int
			var revisedDigest string
			finding := proof.CriticFinding{Category: "logic_gap", Severity: "major", NodeID: "base", Detail: "Clarify the missing implication."}
			svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				switch req.Role {
				case "strategist":
					strategistCalls++
					if strategistCalls == 1 {
						return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True"))))
					}
					if strategistCalls != 2 {
						return nil, errors.New("critic requested more than one Strategist revision")
					}
					r0 := req.Evidence[criticReviewPath(1, "l01", 0)]
					if len(r0) == 0 || mustCriticReview(t, r0).Verdict != verdict || !strings.Contains(req.Task, "critic") {
						t.Fatal("revision turn lacked critic evidence")
					}
					revised := testBranch("b01", testNode("base", "True"))
					revised.StrategySummary = "Revised strategy"
					return novelty.Canonical(testPlan("blueprint", revised))
				case "critic":
					criticCalls++
					if req.Family != "openai" || req.Model != "gpt-6.3-astra" || req.ToolSocket != "" || req.RWDir != "" || req.Family != r.P.ProverFamily {
						t.Fatal("critic was not read-only openai", req)
					}
					var candidate proof.BlueprintBranch
					must(t, novelty.Decode(req.Evidence[candidateBlueprintPath], &candidate))
					if candidate.LineageID != "l01" || candidate.CriticReviewSHA256 != "" || digest(req.Evidence[candidateBlueprintPath]) != candidate.CanonicalDigest() {
						t.Fatal("candidate blueprint projection", candidate)
					}
					switch criticCalls {
					case 1:
						if len(req.Evidence[criticReviewPath(1, "l01", 0)]) != 0 || candidate.StrategySummary != "Use arithmetic" {
							t.Fatal("initial review saw prior revision")
						}
						return criticReplyJSON(t, verdict, finding), nil
					case 2:
						if len(req.Evidence[criticReviewPath(1, "l01", 0)]) == 0 || candidate.StrategySummary != "Revised strategy" {
							t.Fatal("second review saw stale candidate", candidate)
						}
						revisedDigest = candidate.CanonicalDigest()
						return criticReplyJSON(t, "PASS"), nil
					default:
						return nil, errors.New("critic called more than r0/r1")
					}
				case "formalizer":
					return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
				default:
					return nil, errors.New("unexpected role")
				}
			}
			m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
			must(t, err)
			if m.Status != proved || m.Stage4Mode != portfolio || strategistCalls != 2 || criticCalls != 2 {
				t.Fatal(m, strategistCalls, criticCalls)
			}
			r0Raw := load(t, r.Path(criticReviewPath(1, "l01", 0)))
			r1Raw := load(t, r.Path(criticReviewPath(1, "l01", 1)))
			r0, r1 := mustCriticReview(t, r0Raw), mustCriticReview(t, r1Raw)
			for _, rec := range []proof.CriticReviewRecord{r0, r1} {
				if rec.RunID != r.P.RunID || rec.WaveEpoch != 1 || rec.LineageID != "l01" || rec.BranchID != "b01" ||
					rec.CriticFamily != "openai" || rec.CriticModel != "gpt-6.3-astra" || rec.Verify(r.K.P, m.ContributingFamilies) != nil {
					t.Fatal("invalid signed review", rec)
				}
			}
			if r0.Revision != 0 || r0.Verdict != verdict || len(r0.Findings) != 1 || r0.Findings[0] != finding {
				t.Fatal("r0 mismatch", r0)
			}
			if r1.Revision != 1 || r1.Verdict != "PASS" || len(r1.Findings) != 0 || r1.BlueprintSHA256 != revisedDigest {
				t.Fatal("r1 mismatch", r1)
			}
			plan := artifact[proof.BlueprintPlan](t, r, blueprintPath)
			if len(plan.Branches) != 1 {
				t.Fatal(plan)
			}
			b := plan.Branches[0]
			if b.LineageID != "l01" || b.CriticReviewSHA256 != digest(r1Raw) || b.LineageExhausted ||
				b.ExhaustedPriorCriticSHA256 != "" || b.SplitParentCriticSHA256 != "" || b.CanonicalDigest() != revisedDigest {
				t.Fatal("committed branch did not bind r1", b)
			}
			var candidate proof.BlueprintBranch
			must(t, novelty.Decode(load(t, r.Path(candidateBlueprintPath)), &candidate))
			if candidate.CriticReviewSHA256 != "" || candidate.CanonicalDigest() != revisedDigest {
				t.Fatal("candidate file not the reviewed branch")
			}
			p, err := proof.VerifyProvenance(r.Dir, r.K.P)
			must(t, err)
			wantManifest, err := novelty.Canonical(map[string]string{
				criticReviewPath(1, "l01", 0): digest(r0Raw), criticReviewPath(1, "l01", 1): digest(r1Raw),
			})
			must(t, err)
			if p.CriticReviewsSHA256 != digest(wantManifest) {
				t.Fatal("critic manifest mismatch", p.CriticReviewsSHA256)
			}
			criticReviews, criticLaunches := 0, 0
			for _, entry := range engineLedger(t, r) {
				if entry.Event == "critic_reviewed" {
					criticReviews++
					if entry.ArtifactSHA256 != digest(r0Raw) && entry.ArtifactSHA256 != digest(r1Raw) {
						t.Fatal("unbound critic ledger artifact", entry)
					}
					if entry.Role != r0.LedgerRole() && entry.Role != r1.LedgerRole() {
						t.Fatal("noncanonical critic role", entry)
					}
				}
				if entry.Event == "worker_launched" && entry.Role == "critic" {
					criticLaunches++
				}
			}
			if criticReviews != 2 || criticLaunches != 2 {
				t.Fatal(criticReviews, criticLaunches)
			}
			assertEpochs(t, r, 1, 3)
			runCheck(t, r, 5, 0, "")
		})
	}
}

func TestProofCriticReplacementSiblingAndExhaustion(t *testing.T) {
	t.Parallel()
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	e := reservedPortfolio(t, r)
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	bad := "∀ (x : ℕ), x < 0"
	branches := map[string]proof.BlueprintBranch{
		"b01": testBranch("b01", testNode("bad", bad)),
		"b02": testBranch("b02", testNode("base", "True")),
		"b03": testBranch("b03", testNode("bad", bad)),
		"b04": testBranch("b04", testNode("base", "True")),
	}
	strategistCalls, criticCalls := 0, 0
	e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		switch req.Role {
		case "critic":
			criticCalls++
			return criticPASSReply(ctx, req)
		case "strategist":
			strategistCalls++
			switch strategistCalls {
			case 1:
				return novelty.Canonical(testPlan("blueprint", branches["b01"], branches["b02"]))
			case 2:
				return novelty.Canonical(testPlan("replacement", branches["b02"], branches["b03"]))
			case 3:
				return novelty.Canonical(testPlan("replacement", branches["b02"], branches["b04"]))
			default:
				return nil, errors.New("unexpected strategist turn")
			}
		default:
			return nil, errors.New("unexpected role")
		}
	}
	must(t, e.strategize(ctx, "blueprint", nil))
	if criticCalls != 2 || len(e.schedule.active) != 1 {
		t.Fatal("initial review", criticCalls, len(e.schedule.active))
	}
	sibling := e.schedule.active["b02"]
	if sibling == nil {
		t.Fatal("sibling branch missing")
	}
	siblingHash := sibling.plan.CriticReviewSHA256
	if siblingHash == "" || sibling.plan.LineageID != "l02" {
		t.Fatal("sibling binding", sibling.plan)
	}
	r0L01 := load(t, r.Path(criticReviewPath(1, "l01", 0)))
	r0L02 := load(t, r.Path(criticReviewPath(1, "l02", 0)))
	if mustCriticReview(t, r0L01).BranchID != "b01" || mustCriticReview(t, r0L02).BranchID != "b02" {
		t.Fatal("initial review files")
	}
	must(t, e.strategize(ctx, "replacement", nil))
	if criticCalls != 3 {
		t.Fatal("replacement b02 did not use remaining r1", criticCalls)
	}
	r1L01 := load(t, r.Path(criticReviewPath(1, "l01", 1)))
	if mustCriticReview(t, r1L01).BranchID != "b03" || mustCriticReview(t, r1L01).Revision != 1 {
		t.Fatal("r1 not reviewed on replacement", mustCriticReview(t, r1L01))
	}
	planAfterReplace := artifact[proof.BlueprintPlan](t, r, blueprintPath)
	replacement := byBranch(planAfterReplace.Branches)["b03"]
	if replacement.LineageID != "l01" || replacement.CriticReviewSHA256 != digest(r1L01) || replacement.LineageExhausted ||
		replacement.ExhaustedPriorCriticSHA256 != "" || replacement.SplitParentCriticSHA256 != "" {
		t.Fatal("replacement snapshot", replacement)
	}
	if got := byBranch(planAfterReplace.Branches)["b02"]; got.CriticReviewSHA256 != siblingHash || got.LineageID != "l02" {
		t.Fatal("replacement touched unaffected sibling", got)
	}
	if fileExists(r.Path(criticReviewPath(1, "l02", 1))) == nil {
		t.Fatal("sibling was re-reviewed")
	}
	must(t, e.strategize(ctx, "replacement", nil))
	if criticCalls != 3 {
		t.Fatal("exhausted replacement called critic again", criticCalls)
	}
	if fileExists(r.Path(criticReviewPath(1, "l01", 2))) == nil {
		t.Fatal("r2 record created")
	}
	planAfterExhaust := artifact[proof.BlueprintPlan](t, r, blueprintPath)
	exhausted := byBranch(planAfterExhaust.Branches)["b04"]
	r1SHA := digest(r1L01)
	if exhausted.LineageID != "l01" || exhausted.CriticReviewSHA256 != "" || !exhausted.LineageExhausted ||
		exhausted.ExhaustedPriorCriticSHA256 != r1SHA || exhausted.SplitParentCriticSHA256 != "" {
		t.Fatal("exhausted snapshot", exhausted)
	}
	if got := byBranch(planAfterExhaust.Branches)["b02"]; got.CriticReviewSHA256 != siblingHash || got.LineageID != "l02" {
		t.Fatal("exhaustion touched sibling", got)
	}
	reviews := 0
	for _, entry := range engineLedger(t, r) {
		if entry.Event == "critic_reviewed" {
			reviews++
		}
	}
	if reviews != 3 {
		t.Fatal("critic ledger count", reviews)
	}
	_, err := e.sealStop(interrupted, 0)
	must(t, err)
	releasePortfolioLease(t, e)
	p, err := proof.VerifyProvenance(r.Dir, r.K.P)
	must(t, err)
	if p.Status != interrupted {
		t.Fatal("exhausted replacement snapshot did not seal", p)
	}
}

func TestProofCriticSplitPropagationWithoutExtraCalls(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		name   string
		prior  proof.BlueprintBranch
		want   string
		failed bool
	}{
		{"direct", proof.BlueprintBranch{BranchID: "b01", LineageID: "l01", CriticReviewSHA256: digest([]byte("r0"))}, digest([]byte("r0")), false},
		{"exhausted", proof.BlueprintBranch{BranchID: "b01", LineageID: "l01", LineageExhausted: true, ExhaustedPriorCriticSHA256: digest([]byte("r1"))}, digest([]byte("r1")), false},
		{"recursive", proof.BlueprintBranch{BranchID: "b01", LineageID: "l01", SplitParentCriticSHA256: digest([]byte("r0"))}, digest([]byte("r0")), false},
		{"missing", proof.BlueprintBranch{BranchID: "b01", LineageID: "l01"}, "", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			plans := []proof.BlueprintBranch{{BranchID: "b01", Nodes: []proof.BlueprintNode{testNode("n", "True")}}}
			err := e2Derive(plans, "b01", tc.prior)
			if (err != nil) != tc.failed {
				t.Fatal(err)
			}
			if tc.failed {
				return
			}
			b := plans[0]
			if b.CriticReviewSHA256 != "" || b.LineageExhausted || b.ExhaustedPriorCriticSHA256 != "" || b.SplitParentCriticSHA256 != tc.want || b.LineageID != "l01" {
				t.Fatal("wrong split binding", b)
			}
		})
	}

	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	e := reservedPortfolio(t, r)
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	criticCalls := 0
	e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		switch req.Role {
		case "strategist":
			return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "1 = 1"))))
		case "critic":
			criticCalls++
			return criticPASSReply(ctx, req)
		default:
			return nil, errors.New("unexpected role")
		}
	}
	must(t, e.strategize(ctx, "blueprint", nil))
	r0 := load(t, r.Path(criticReviewPath(1, "l01", 0)))
	parent := e.schedule.active["b01"]
	if parent == nil || parent.plan.CriticReviewSHA256 != digest(r0) {
		t.Fatal("parent not reviewed")
	}
	split := &splitRequest{BranchID: "b01", Parent: "base", Depth: 1}
	splitPlanBranch := testPlan("split_sorry", testBranch("b01", testChildren("base", 2, "left", "right")...))
	must(t, e.commitPlan(ctx, splitPlanBranch, split))
	if criticCalls != 1 {
		t.Fatal("split invoked critic", criticCalls)
	}
	parent = e.schedule.active["b01"]
	if parent.plan.SplitParentCriticSHA256 != digest(r0) || parent.plan.CriticReviewSHA256 != "" ||
		parent.plan.LineageExhausted || parent.plan.ExhaustedPriorCriticSHA256 != "" || parent.plan.LineageID != "l01" {
		t.Fatal("first split binding", parent.plan)
	}
	recursive := &splitRequest{BranchID: "b01", Parent: "left", Depth: 2}
	splitPlanBranch = testPlan("split_sorry", testBranch("b01", testChildren("left", 3, "ll", "lr")...))
	must(t, e.commitPlan(ctx, splitPlanBranch, recursive))
	if criticCalls != 1 {
		t.Fatal("recursive split invoked critic", criticCalls)
	}
	parent = e.schedule.active["b01"]
	if parent.plan.SplitParentCriticSHA256 != digest(r0) || parent.plan.CriticReviewSHA256 != "" || parent.plan.ExhaustedPriorCriticSHA256 != "" {
		t.Fatal("recursive split failed to propagate parent digest", parent.plan)
	}
	if fileExists(r.Path(criticReviewPath(1, "l01", 1))) == nil {
		t.Fatal("split created a critic revision")
	}
}

// e2Derive isolates deriveSplitCriticBinding without an engine.
func e2Derive(plans []proof.BlueprintBranch, branchID string, prior proof.BlueprintBranch) error {
	e := &proofEngine{}
	return e.deriveSplitCriticBinding(plans, branchID, prior)
}

func TestProofCriticHintTriageMutationReviewsAtR1(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	r.P.BudgetCap.MaxWaves = 1
	admit(t, r)
	svc := testServices(t, r)
	triaged := false
	delivered := make(chan struct{})
	criticCalls := 0
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role == "critic" {
			criticCalls++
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
			select {
			case <-delivered:
				return []byte(`{}`), nil
			case <-ctx.Done():
				return nil, ctx.Err()
			case <-time.After(5 * time.Second):
				return nil, errors.New("hint triage did not run")
			}
		}
		p := testPlan("blueprint", testBranch("b01", testNode("base", "True")))
		if strings.Contains(req.Task, `"mode":"hint_triage"`) {
			triaged = true
			close(delivered)
			p.Mode = "hint_triage"
			p.AcknowledgedHintIDs = []string{"h2"}
			p.HintPlanBindings = []proof.HintPlanBinding{{HintID: "h2", Action: "pivot_branch", BranchID: "b01", NodeIDs: []string{"base"}}}
			p.Branches[0].StrategySummary = "Changed strategy"
			p.Branches[0].Nodes[0].TacticFamily = "omega"
		}
		return novelty.Canonical(p)
	}
	m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
	if !triaged || !errors.Is(err, ErrGuardStop) || criticCalls != 2 {
		t.Fatal(triaged, m, err, criticCalls)
	}
	if _, err := os.Stat(r.Path(criticReviewPath(1, "l01", 1))); err != nil {
		t.Fatal("hint triage mutation did not review at r1", err)
	}
	plan := artifact[proof.BlueprintPlan](t, r, blueprintPath)
	b := byBranch(plan.Branches)["b01"]
	if b.LineageID != "l01" || b.CriticReviewSHA256 != digest(load(t, r.Path(criticReviewPath(1, "l01", 1)))) || b.LineageExhausted {
		t.Fatal("hint triage binding", b)
	}
}

func TestProofCriticFallbackAndNonRetiredFatal(t *testing.T) {
	for _, mode := range []string{"timeout", "invalid-json"} {
		t.Run(mode, func(t *testing.T) {
			t.Parallel()
			r := sample(t)
			moonshot(t, r)
			admit(t, r)
			e := reservedPortfolio(t, r)
			ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
			defer cancel()
			e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				if req.Role == "strategist" {
					return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True"))))
				}
				if req.Role == "critic" {
					if mode == "timeout" {
						return nil, context.DeadlineExceeded
					}
					return []byte(`{invalid`), nil
				}
				return nil, errors.New("unexpected role")
			}
			must(t, e.strategize(ctx, "blueprint", nil))
			raw := load(t, r.Path(criticReviewPath(1, "l01", 0)))
			rec := mustCriticReview(t, raw)
			var retiredTab string
			for _, entry := range engineLedger(t, r) {
				if entry.Event == "worker_launched" && entry.Role == "critic" && entry.Family == r.P.ProverFamily {
					retiredTab = entry.ControllerTabID
				}
			}
			if rec.Verdict != "INCONCLUSIVE_FALLBACK" || rec.Findings == nil || len(rec.Findings) != 0 ||
				rec.ControllerTabID == "" || rec.ControllerTabID != retiredTab ||
				rec.CriticFamily != r.P.ProverFamily || rec.Verify(r.K.P, e.families) != nil {
				t.Fatal("fallback record", rec, retiredTab)
			}
			plan := artifact[proof.BlueprintPlan](t, r, blueprintPath)
			b := byBranch(plan.Branches)["b01"]
			if b.CriticReviewSHA256 != digest(raw) || b.LineageExhausted || b.ExhaustedPriorCriticSHA256 != "" {
				t.Fatal("fallback binding", b)
			}
		})
	}

	t.Run("non-retired", func(t *testing.T) {
		t.Parallel()
		r := sample(t)
		moonshot(t, r)
		admit(t, r)
		e := reservedPortfolio(t, r)
		ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
		defer cancel()
		e.tools.actor = nil
		e.tools.retire = func(string) error { return errors.New("unconfirmed retirement") }
		b := testBranch("b01", testNode("base", "True"))
		b.LineageID = "l01"
		if _, _, _, err := e.callCritic(ctx, b); err == nil {
			t.Fatal("accepted unretired critic")
		}
		if fileExists(r.Path(criticReviewDir)) == nil {
			t.Fatal("published review without retirement")
		}
	})
}

func TestProofCriticCrashReconciliationAndIdempotence(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	e := reservedPortfolio(t, r)
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role != "critic" {
			return nil, errors.New("unexpected role")
		}
		return criticPASSReply(ctx, req)
	}
	out, err := e.callRunnerWithOutcome(ctx, runnerRequest{Role: "critic", Family: e.problem.ProverFamily, Task: "critic"})
	must(t, err)
	if !out.Launched || !out.Retired || out.TabID == "" {
		t.Fatal("critic launch did not retire", out)
	}
	branch := testBranch("b01", testNode("base", "True"))
	branch.LineageID = "l01"
	record := proveCriticRecord(t, e, branch, 0, "PASS", nil, out.TabID)
	raw, err := novelty.Canonical(record)
	must(t, err)
	must(t, e.pin.WriteImmutable(criticReviewPath(1, "l01", 0), raw))
	before := len(engineLedger(t, r))
	must(t, e.reconcileOrphanCriticReviews())
	entries := engineLedger(t, r)
	if len(entries) != before+1 {
		t.Fatal("orphan critic review not reconciled", len(entries), before)
	}
	last := entries[len(entries)-1]
	if last.Event != "critic_reviewed" || last.ArtifactSHA256 != digest(raw) || last.Family != "openai" ||
		last.Role != record.LedgerRole() || last.ControllerTabID != out.TabID || last.Epoch != 1 {
		t.Fatal("wrong reconciled ledger entry", last)
	}
	must(t, reconcileOrphanCriticReviews(e))
	if entries2 := engineLedger(t, r); len(entries2) != len(entries) {
		t.Fatal("second reconciliation was not idempotent")
	}
	got, sha, ok, err := e.loadCriticReview(1, "l01", 0)
	must(t, err)
	if !ok || sha != digest(raw) || got.Verdict != "PASS" {
		t.Fatal("reconciled review unreadable", got)
	}
}

func TestProofCriticRejectsReSignedWrongAuthority(t *testing.T) {
	cases := []struct {
		name   string
		mutate func(*proof.CriticReviewRecord)
		policy bool
	}{
		{"wrong-model", func(r *proof.CriticReviewRecord) { r.CriticModel = "gemini-4-neon" }, false},
		{"wrong-family", func(r *proof.CriticReviewRecord) { r.CriticFamily, r.CriticModel = "google", "gemini-4-neon" }, false},
		{"uncredited-family", func(r *proof.CriticReviewRecord) { r.CriticFamily, r.CriticModel = "deepseek", "deepseek-v4.1-flash" }, false},
		{"wrong-policy", func(*proof.CriticReviewRecord) {}, true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			r := sample(t)
			moonshot(t, r)
			admit(t, r)
			e := reservedPortfolio(t, r)
			ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
			defer cancel()
			e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				if req.Role != "critic" {
					return nil, errors.New("unexpected role")
				}
				return criticPASSReply(ctx, req)
			}
			out, err := e.callRunnerWithOutcome(ctx, runnerRequest{Role: "critic", Family: e.problem.ProverFamily, Task: "critic"})
			must(t, err)
			branch := testBranch("b01", testNode("base", "True"))
			branch.LineageID = "l01"
			record := proveCriticRecord(t, e, branch, 0, "PASS", nil, out.TabID)
			tc.mutate(&record)
			must(t, record.Validate())
			record.Signature, err = novelty.SignV3(e.auth.TrustDir, e.policy, novelty.V4CriticReview, record)
			must(t, err)
			raw, err := novelty.Canonical(record)
			must(t, err)
			must(t, e.pin.WriteImmutable(criticReviewPath(1, "l01", 0), raw))
			if tc.policy {
				pub, _, err := ed25519.GenerateKey(nil)
				must(t, err)
				e.policy.SweepPub = pub
			}
			if err := e.reconcileOrphanCriticReviews(); err == nil {
				t.Fatal("reconciled tampered critic authority")
			}
			if _, _, _, err := e.loadCriticReview(1, "l01", 0); err == nil {
				t.Fatal("loaded tampered critic review")
			}
		})
	}
}

func proveCriticRecord(t testing.TB, e *proofEngine, branch proof.BlueprintBranch, revision int, verdict string, findings []proof.CriticFinding, tab string) proof.CriticReviewRecord {
	t.Helper()
	if findings == nil {
		findings = []proof.CriticFinding{}
	}
	record := proof.CriticReviewRecord{
		SchemaVersion: proof.CriticReviewSchema, RunID: e.problem.RunID, WaveEpoch: e.guard.WavesCompleted,
		LineageID: branch.LineageID, BranchID: branch.BranchID, Revision: revision, BlueprintSHA256: branch.CanonicalDigest(),
		CriticFamily: e.problem.ProverFamily, CriticModel: "gpt-6.3-astra", ControllerTabID: tab, Verdict: verdict,
		Findings: findings, TimestampUTC: timestamp(),
	}
	must(t, record.Validate())
	var err error
	record.Signature, err = novelty.SignV3(e.auth.TrustDir, e.policy, novelty.V4CriticReview, record)
	must(t, err)
	return record
}

func TestProofCriticReplayRejectsMissingAndPostSplitBindings(t *testing.T) {
	t.Parallel()
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	svc := testServices(t, r)
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		switch req.Role {
		case "strategist":
			return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True"))))
		case "critic":
			return criticPASSReply(ctx, req)
		case "formalizer":
			return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
		default:
			return nil, errors.New("unexpected role")
		}
	}
	m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
	must(t, err)
	if m.Status != proved {
		t.Fatal(m)
	}
	if _, err := proof.VerifyProvenance(r.Dir, r.K.P); err != nil {
		t.Fatal(err)
	}
	original := load(t, r.Path(blueprintPath))
	plan := artifact[proof.BlueprintPlan](t, r, blueprintPath)
	reviewRaw := load(t, r.Path(criticReviewPath(1, "l01", 0)))

	mutate := func(change func(*proof.BlueprintBranch)) {
		p := plan
		p.Branches = slices.Clone(plan.Branches)
		change(&p.Branches[0])
		r.Put(t, blueprintPath, v3Bytes(t, p))
		if _, err := proof.VerifyProvenance(r.Dir, r.K.P); err == nil {
			t.Fatal("accepted mutated branch snapshot")
		}
		r.Put(t, blueprintPath, original)
		if _, err := proof.VerifyProvenance(r.Dir, r.K.P); err != nil {
			t.Fatal("baseline broken", err)
		}
	}
	mutate(func(b *proof.BlueprintBranch) {
		b.CriticReviewSHA256, b.LineageExhausted, b.ExhaustedPriorCriticSHA256, b.SplitParentCriticSHA256 = "", false, "", ""
	})
	mutate(func(b *proof.BlueprintBranch) {
		b.CriticReviewSHA256 = ""
		b.SplitParentCriticSHA256 = digest([]byte("not-a-review"))
	})
	mutate(func(b *proof.BlueprintBranch) {
		b.CriticReviewSHA256 = ""
		b.LineageExhausted = true
		b.ExhaustedPriorCriticSHA256 = digest(reviewRaw)
	})
	mutate(func(b *proof.BlueprintBranch) {
		b.CriticReviewSHA256 = ""
		b.LineageID = "l02"
	})
	// The baseline still verifies, then removing the signed r0 file must fail replay.
	must(t, os.Remove(r.Path(criticReviewPath(1, "l01", 0))))
	if _, err := proof.VerifyProvenance(r.Dir, r.K.P); err == nil {
		t.Fatal("accepted missing critic review file")
	}
}

func appendScreenRevision(t testing.TB, r *runfixture.Run, branch, node, statement string) {
	t.Helper()
	n := testNode(node, statement)
	n.NodeRevision = 2
	n.FalsifySpec.NodeRevision = 2
	spec := plannedCheck(branch, n)
	_, err := fixtureCheck(t.Context(), r.Dir, branch, spec)
	must(t, err)
}

func reopenPortfolio(t *testing.T, r *runfixture.Run) *proofEngine {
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
	if present(e.root, guardPath) {
		must(t, decode(e.root, guardPath, &e.guard))
	}
	if present(e.root, graphPath) {
		raw, err := e.pin.ReadFile(graphPath, 64<<20)
		must(t, err)
		must(t, proof.Decode(raw, &e.graph))
	}
	e.screened = map[screenKey]proof.SubLemmaScreenRecord{}
	return e
}

func TestProofCriticDirectSwapReclaimsLineageAndExhaustion(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	e := reservedPortfolio(t, r)
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	b01 := testBranch("b01", testNode("base", "True"))
	b02 := testBranch("b02", testNode("base", "True"))
	revised := testBranch("b01", testNode("base", "True"))
	revised.StrategySummary = "Revised strategy"
	exhausted := testBranch("b01", testNode("base", "True"))
	exhausted.StrategySummary = "Exhausted strategy"
	b03 := testBranch("b03", testNode("fresh", "1 = 1"))
	strategistCalls, criticCalls := 0, 0
	finding := proof.CriticFinding{Category: "logic_gap", Severity: "major", NodeID: "base", Detail: "Clarify."}
	e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		switch req.Role {
		case "critic":
			criticCalls++
			if criticCalls == 1 {
				return criticReplyJSON(t, "REVISE_SKETCH", finding), nil
			}
			return criticPASSReply(ctx, req)
		case "strategist":
			strategistCalls++
			switch strategistCalls {
			case 1:
				return novelty.Canonical(testPlan("blueprint", b01, b02))
			case 2:
				return novelty.Canonical(testPlan("blueprint", revised, b02))
			case 3:
				return novelty.Canonical(testPlan("blueprint", exhausted, b02))
			case 4:
				return novelty.Canonical(testPlan("blueprint", b02, b03))
			default:
				return nil, errors.New("unexpected strategist turn")
			}
		default:
			return nil, errors.New("unexpected role")
		}
	}
	must(t, e.strategize(ctx, "blueprint", nil))
	if criticCalls != 3 {
		t.Fatal("initial review calls", criticCalls)
	}
	must(t, e.strategize(ctx, "blueprint", nil))
	if criticCalls != 3 {
		t.Fatal("exhaustion transition called critic", criticCalls)
	}
	if b := e.schedule.active["b01"]; b == nil || !b.plan.LineageExhausted || b.plan.LineageID != "l01" {
		t.Fatal("b01 not exhausted", b)
	}
	must(t, e.strategize(ctx, "blueprint", nil))
	if strategistCalls != 4 || criticCalls != 3 {
		t.Fatal("direct swap invoked critic or missed turn", strategistCalls, criticCalls)
	}
	if e.schedule.active["b01"] != nil {
		t.Fatal("dropped branch still active")
	}
	b3 := e.schedule.active["b03"]
	r1SHA := digest(load(t, r.Path(criticReviewPath(1, "l01", 1))))
	if b3 == nil || b3.plan.LineageID != "l01" || !b3.plan.LineageExhausted || b3.plan.CriticReviewSHA256 != "" || b3.plan.ExhaustedPriorCriticSHA256 != r1SHA {
		t.Fatal("replacement did not inherit exhausted lineage", b3)
	}
	if _, ok := e.schedule.lineages["b01"]; ok {
		t.Fatal("dropped active branch lineage retained", e.schedule.lineages)
	}
}

func TestProofCriticRealignBetweenReviewAndCommit(t *testing.T) {
	t.Run("commit-sentinel", func(t *testing.T) {
		r := sample(t)
		moonshot(t, r)
		admit(t, r)
		e := reservedPortfolio(t, r)
		ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
		defer cancel()
		e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
			if req.Role == "strategist" {
				return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True"))))
			}
			if req.Role == "critic" {
				return criticPASSReply(ctx, req)
			}
			return nil, errors.New("unexpected role")
		}
		p, err := e.askStrategist(ctx, "blueprint", nil)
		must(t, err)
		published := false
		p, err = e.criticReviewPlan(ctx, p, "blueprint", &published)
		must(t, err)
		appendScreenRevision(t, r, "b01", "base", "True ∧ True")
		if err := e.commitPlan(ctx, p, nil); !errors.Is(err, errRealignCritic) {
			t.Fatalf("commitPlan did not require realignment: %v", err)
		}
		if len(e.schedule.active) != 0 || fileExists(r.Path(blueprintPath)) == nil {
			t.Fatal("failed commit mutated state or blueprint")
		}
	})
	t.Run("strategize-rebinds", func(t *testing.T) {
		r := sample(t)
		moonshot(t, r)
		admit(t, r)
		e := reservedPortfolio(t, r)
		ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
		defer cancel()
		strategistCalls, criticCalls := 0, 0
		e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
			switch req.Role {
			case "strategist":
				strategistCalls++
				if strategistCalls != 1 {
					return nil, errors.New("realign reran strategist")
				}
				return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True"))))
			case "critic":
				criticCalls++
				if criticCalls == 1 {
					appendScreenRevision(t, r, "b01", "base", "True ∧ True")
				}
				return criticPASSReply(ctx, req)
			default:
				return nil, errors.New("unexpected role")
			}
		}
		must(t, e.strategize(ctx, "blueprint", nil))
		if strategistCalls != 1 || criticCalls != 2 {
			t.Fatal("realign turn counts", strategistCalls, criticCalls)
		}
		plan := artifact[proof.BlueprintPlan](t, r, blueprintPath)
		b := byBranch(plan.Branches)["b01"]
		r0Raw := load(t, r.Path(criticReviewPath(1, "l01", 0)))
		r1Raw := load(t, r.Path(criticReviewPath(1, "l01", 1)))
		r1 := mustCriticReview(t, r1Raw)
		if b.CriticReviewSHA256 != digest(r1Raw) || b.CriticReviewSHA256 == digest(r0Raw) || b.CanonicalDigest() != r1.BlueprintSHA256 {
			t.Fatal("stale critic binding committed", b, r1)
		}
		_, err := e.sealStop(interrupted, 0)
		must(t, err)
		releasePortfolioLease(t, e)
		p, err := proof.VerifyProvenance(r.Dir, r.K.P)
		must(t, err)
		if p.Status != interrupted {
			t.Fatal(p)
		}
	})
}

func TestProofCriticSplitPreservesSiblingDigest(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	e := reservedPortfolio(t, r)
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		switch req.Role {
		case "strategist":
			return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "1 = 1")), testBranch("b02", testNode("base", "True"))))
		case "critic":
			return criticPASSReply(ctx, req)
		default:
			return nil, errors.New("unexpected role")
		}
	}
	must(t, e.strategize(ctx, "blueprint", nil))
	before := byBranch(artifact[proof.BlueprintPlan](t, r, blueprintPath).Branches)["b02"]
	if before.CriticReviewSHA256 == "" {
		t.Fatal("sibling not reviewed", before)
	}
	appendScreenRevision(t, r, "b02", "base", "True ∧ True")
	split := &splitRequest{BranchID: "b01", Parent: "base", Depth: 1}
	splitPlan := testPlan("split_sorry", testBranch("b01", testChildren("base", 2, "left", "right")...))
	must(t, e.commitPlan(ctx, splitPlan, split))
	after := byBranch(artifact[proof.BlueprintPlan](t, r, blueprintPath).Branches)["b02"]
	if after.CanonicalDigest() != before.CanonicalDigest() || after.CriticReviewSHA256 != before.CriticReviewSHA256 || !reflect.DeepEqual(after.Nodes, before.Nodes) {
		t.Fatal("split realigned unaffected sibling", before, after)
	}
	_, err := e.sealStop(interrupted, 0)
	must(t, err)
	releasePortfolioLease(t, e)
	p, err := proof.VerifyProvenance(r.Dir, r.K.P)
	must(t, err)
	if p.Status != interrupted {
		t.Fatal(p)
	}
}

func TestProofCriticRevisionPreservesQueryDispositions(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	svc := testServices(t, r)
	svc.transport = proofTransport(func(req *http.Request) (*http.Response, error) {
		if req.URL.Host != "export.arxiv.org" {
			return nil, errors.New("unexpected external query")
		}
		data := `<feed xmlns="http://www.w3.org/2005/Atom"><entry><id>http://arxiv.org/abs/2401.00001v2</id><title>First</title><summary>Arithmetic</summary></entry></feed>`
		return &http.Response{StatusCode: 200, Header: http.Header{}, Body: io.NopCloser(strings.NewReader(data))}, nil
	})
	turns, criticCalls := 0, 0
	finding := proof.CriticFinding{Category: "logic_gap", Severity: "major", NodeID: "base", Detail: "Clarify the implication."}
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		switch req.Role {
		case "strategist":
			turns++
			switch turns {
			case 1:
				p := testPlan("blueprint", testBranch("b01", testNode("base", "True")))
				p.MidproofQueries = []proof.MidproofQuery{{Source: "arxiv_api", Query: "public mathematics", TopK: 1, BranchID: "b01"}}
				return novelty.Canonical(p)
			case 2:
				p := testPlan("blueprint", testBranch("b01", testNode("base", "True")))
				p.QueryDispositions = []proof.QueryDisposition{{QueryID: "q-001", Disposition: "used_in_plan", CanonicalID: "arxiv:2401.00001v2"}}
				return novelty.Canonical(p)
			case 3:
				revised := testBranch("b01", testNode("base", "True"))
				revised.StrategySummary = "Revised strategy"
				return novelty.Canonical(testPlan("blueprint", revised))
			default:
				return nil, errors.New("unexpected strategist turn")
			}
		case "critic":
			criticCalls++
			if criticCalls == 1 {
				return criticReplyJSON(t, "REVISE_SKETCH", finding), nil
			}
			return criticPASSReply(ctx, req)
		case "formalizer":
			return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
		default:
			return nil, errors.New("unexpected role")
		}
	}
	m, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
	must(t, err)
	if m.Status != proved || turns != 3 || criticCalls != 2 {
		t.Fatal(m, turns, criticCalls)
	}
	plan := artifact[proof.BlueprintPlan](t, r, blueprintPath)
	if !slices.Equal(plan.QueryDispositions, []proof.QueryDisposition{{QueryID: "q-001", Disposition: "used_in_plan", CanonicalID: "arxiv:2401.00001v2"}}) {
		t.Fatal("critic revision dropped query dispositions", plan.QueryDispositions)
	}
	trace := artifact[proof.CitationsTrace](t, r, tracePath)
	if len(trace.Entries) != 1 || !trace.Entries[0].UsedInWinningProof || trace.Entries[0].Disposition != "used_in_winning_proof" {
		t.Fatal(trace)
	}
	runCheck(t, r, 5, 0, "")
}

func TestProofCriticWave2CrashBeforeCommitRecovery(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	e := reservedPortfolio(t, r)
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		switch req.Role {
		case "strategist":
			return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "1 = 1"))))
		case "critic":
			return criticPASSReply(ctx, req)
		default:
			return nil, errors.New("unexpected role")
		}
	}
	must(t, e.strategize(ctx, "blueprint", nil))
	split := &splitRequest{BranchID: "b01", Parent: "base", Depth: 1}
	splitPlan := testPlan("split_sorry", testBranch("b01", testChildren("base", 2, "left", "right")...))
	must(t, e.commitPlan(ctx, splitPlan, split))
	must(t, e.reserveEpoch())
	branch := e.schedule.active["b01"].plan
	out, err := e.callRunnerWithOutcome(ctx, runnerRequest{Role: "critic", Family: e.problem.ProverFamily, Task: "critic"})
	must(t, err)
	record := proveCriticRecord(t, e, branch, 0, "PASS", nil, out.TabID)
	raw, err := novelty.Canonical(record)
	must(t, err)
	must(t, e.pin.WriteImmutable(criticReviewPath(2, "l01", 0), raw))
	must(t, e.reconcileOrphanCriticReviews())
	_, err = e.sealStop(interrupted, 0)
	must(t, err)
	releasePortfolioLease(t, e)
	p, err := proof.VerifyProvenance(r.Dir, r.K.P)
	must(t, err)
	if p.Status != interrupted {
		t.Fatal(p)
	}
}

func TestProofCriticReconcileCleansPublishTempAndRejectsUnsafeEntries(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	e := reservedPortfolio(t, r)
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if req.Role != "critic" {
			return nil, errors.New("unexpected role")
		}
		return criticPASSReply(ctx, req)
	}
	out, err := e.callRunnerWithOutcome(ctx, runnerRequest{Role: "critic", Family: e.problem.ProverFamily, Task: "critic"})
	must(t, err)
	branch := testBranch("b01", testNode("base", "True"))
	branch.LineageID = "l01"
	record := proveCriticRecord(t, e, branch, 0, "PASS", nil, out.TabID)
	raw, err := novelty.Canonical(record)
	must(t, err)
	must(t, e.pin.WriteImmutable(criticReviewPath(1, "l01", 0), raw))
	temp := filepath.Join(r.Path(criticReviewDir), ".publish-interrupted123")
	must(t, os.WriteFile(temp, []byte("partial"), 0600))
	hard := filepath.Join(r.Path(criticReviewDir), ".publish-hardlinked")
	must(t, os.WriteFile(hard, []byte("partial"), 0600))
	peer := filepath.Join(r.Dir, "publish-hardlink-peer")
	must(t, os.Link(hard, peer))
	t.Cleanup(func() { _ = os.Remove(peer) })
	must(t, e.reconcileOrphanCriticReviews())
	for _, path := range []string{temp, hard} {
		if _, err := os.Lstat(path); !errors.Is(err, os.ErrNotExist) {
			t.Fatal("publish temp not cleaned", path, err)
		}
	}
	triple := filepath.Join(r.Path(criticReviewDir), ".publish-triple")
	must(t, os.WriteFile(triple, []byte("partial"), 0600))
	peer2 := filepath.Join(r.Dir, "publish-hardlink-peer2")
	peer3 := filepath.Join(r.Dir, "publish-hardlink-peer3")
	must(t, os.Link(triple, peer2))
	must(t, os.Link(triple, peer3))
	if err := e.reconcileOrphanCriticReviews(); err == nil {
		t.Fatal("reconcile unlinked Nlink==3 publish temp")
	}
	must(t, os.Remove(triple))
	must(t, os.Remove(peer2))
	must(t, os.Remove(peer3))
	found := false
	for _, entry := range engineLedger(t, r) {
		if entry.Event == "critic_reviewed" && entry.ArtifactSHA256 == digest(raw) {
			found = true
		}
	}
	if !found {
		t.Fatal("orphan review not reconciled")
	}
	_, err = e.sealStop(interrupted, 0)
	must(t, err)
	releasePortfolioLease(t, e)
	if _, err := proof.VerifyProvenance(r.Dir, r.K.P); err != nil {
		t.Fatal(err)
	}
	link := filepath.Join(r.Path(criticReviewDir), ".publish-symlink")
	must(t, os.Symlink("1_l01_r0.json", link))
	if err := e.reconcileOrphanCriticReviews(); err == nil {
		t.Fatal("reconcile removed or accepted symlink")
	}
	if st, err := os.Lstat(link); err != nil || st.Mode()&os.ModeSymlink == 0 {
		t.Fatal("symlink was altered", st, err)
	}
	must(t, os.Remove(link))
	evil := filepath.Join(r.Path(criticReviewDir), "evil.txt")
	must(t, os.WriteFile(evil, []byte("stray"), 0600))
	if err := e.reconcileOrphanCriticReviews(); err == nil {
		t.Fatal("reconcile accepted stray file")
	}

	// An in-run symlinked review directory must fail closed everywhere.
	r2 := sample(t)
	moonshot(t, r2)
	admit(t, r2)
	e2 := reservedPortfolio(t, r2)
	must(t, os.Mkdir(r2.Path(proofDir+"/fake_reviews"), 0700))
	must(t, os.Symlink("fake_reviews", r2.Path(criticReviewDir)))
	if err := e2.reconcileOrphanCriticReviews(); err == nil {
		t.Fatal("accepted symlinked critic review directory")
	}
	if _, err := e2.loadCriticState(1, "l01"); err == nil {
		t.Fatal("loadCriticState followed review directory symlink")
	}
	if _, err := e2.evidence(); err == nil {
		t.Fatal("evidence followed review directory symlink")
	}
}

// deadlineTrigger lets a test expire the proof deadline deterministically at a
// chosen boundary without a wall-clock race.
type deadlineTrigger struct {
	context.Context
	done chan struct{}
}

func (c *deadlineTrigger) Deadline() (time.Time, bool) { return time.Time{}, false }
func (c *deadlineTrigger) Done() <-chan struct{}       { return c.done }
func (c *deadlineTrigger) Err() error {
	select {
	case <-c.done:
		return context.DeadlineExceeded
	default:
		return nil
	}
}
func (c *deadlineTrigger) expire() {
	select {
	case <-c.done:
	default:
		close(c.done)
	}
}

func TestProofCriticSplitAfterSiblingGateEdits(t *testing.T) {
	for _, mode := range []string{"reverted-helper", "surviving-statement"} {
		t.Run(mode, func(t *testing.T) {
			r := sample(t)
			moonshot(t, r)
			admit(t, r)
			e := reservedPortfolio(t, r)
			ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
			defer cancel()
			e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
				switch req.Role {
				case "strategist":
					return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "1 = 1")), testBranch("b02", testNode("base", "True"))))
				case "critic":
					return criticPASSReply(ctx, req)
				default:
					return nil, errors.New("unexpected role")
				}
			}
			must(t, e.strategize(ctx, "blueprint", nil))
			before := byBranch(artifact[proof.BlueprintPlan](t, r, blueprintPath).Branches)["b02"]
			if before.CriticReviewSHA256 == "" {
				t.Fatal("sibling not reviewed", before)
			}
			sibling := e.schedule.active["b02"]
			if sibling == nil {
				t.Fatal("missing sibling branch")
			}
			sol := r.Path(branchDir("b02") + "/Solution")
			must(t, os.MkdirAll(sol, 0700))
			pin, err := proof.PinDir(sol)
			must(t, err)
			t.Cleanup(func() { must(t, pin.Close()) })
			if e.branchPins == nil {
				e.branchPins = map[string]*proof.PinnedDir{}
			}
			e.branchPins["b02"] = pin
			var record proof.SubLemmaScreenRecord
			if mode == "reverted-helper" {
				spec := plannedCheck("b02", sibling.plan.Nodes[0])
				spec.NodeRevision, spec.StatementRef.NodeRevision = 3, 3
				record, err = fixtureCheck(ctx, r.Dir, "b02", spec)
				must(t, err)
			} else {
				edited := testNode("base", "True ∧ True")
				edited.NodeRevision, edited.FalsifySpec.NodeRevision = 2, 2
				record, err = fixtureCheck(ctx, r.Dir, "b02", plannedCheck("b02", edited))
				must(t, err)
			}
			e.tools.screen = func(context.Context, proof.HelperScreenOptions) (proof.ScreenedSolution, error) {
				return proof.ScreenedSolution{Files: map[string][]byte{}, Records: []proof.SubLemmaScreenRecord{record}}, nil
			}
			if _, err := e.gate(ctx, sibling); err != nil {
				t.Fatal(err)
			}
			switch mode {
			case "reverted-helper":
				if sibling.plan.Nodes[0].NodeRevision != 3 {
					t.Fatal("gate did not mutate sibling plan", sibling.plan.Nodes[0])
				}
			case "surviving-statement":
				n := graphNode(&e.graph, "b02:base")
				if n == nil || n.NodeRevision != 2 || n.LeanStatementSHA256 != digest([]byte("True ∧ True")) || sibling.plan.Nodes[0].NodeRevision != 1 {
					t.Fatal("gate did not advance sibling graph", n, sibling.plan.Nodes[0])
				}
			}
			split := &splitRequest{BranchID: "b01", Parent: "base", Depth: 1}
			splitPlan := testPlan("split_sorry", testBranch("b01", testChildren("base", 2, "left", "right")...))
			must(t, e.commitPlan(ctx, splitPlan, split))
			after := byBranch(artifact[proof.BlueprintPlan](t, r, blueprintPath).Branches)["b02"]
			if after.CanonicalDigest() != before.CanonicalDigest() || after.CriticReviewSHA256 != before.CriticReviewSHA256 || !reflect.DeepEqual(after.Nodes, before.Nodes) {
				t.Fatal("split changed sibling snapshot", before, after)
			}
			_, err = e.sealStop(interrupted, 0)
			must(t, err)
			releasePortfolioLease(t, e)
			p, err := proof.VerifyProvenance(r.Dir, r.K.P)
			must(t, err)
			if p.Status != interrupted {
				t.Fatal(p)
			}
		})
	}
}

func TestProofCriticSplitSkipsFalsifiedSiblingRescreen(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	e := reservedPortfolio(t, r)
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	b02Node := testNode("base", "∀ (x : ℕ), x < 0")
	b02Node.Critical = false
	b02 := testBranch("b02", b02Node)
	e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		switch req.Role {
		case "strategist":
			return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "1 = 1")), b02))
		case "critic":
			return criticPASSReply(ctx, req)
		default:
			return nil, errors.New("unexpected role")
		}
	}
	must(t, e.strategize(ctx, "blueprint", nil))
	before := byBranch(artifact[proof.BlueprintPlan](t, r, blueprintPath).Branches)["b02"]
	if before.CriticReviewSHA256 == "" {
		t.Fatal("sibling not reviewed", before)
	}
	sibling := e.schedule.active["b02"]
	if sibling == nil || sibling.plan.Nodes[0].NodeRevision != 1 {
		t.Fatal("missing sibling branch", sibling)
	}
	sol := r.Path(branchDir("b02") + "/Solution")
	must(t, os.MkdirAll(sol, 0700))
	pin, err := proof.PinDir(sol)
	must(t, err)
	t.Cleanup(func() { must(t, pin.Close()) })
	if e.branchPins == nil {
		e.branchPins = map[string]*proof.PinnedDir{}
	}
	e.branchPins["b02"] = pin
	edited := testNode("base", "True ∧ True")
	edited.NodeRevision, edited.FalsifySpec.NodeRevision = 2, 2
	record, err := fixtureCheck(ctx, r.Dir, "b02", plannedCheck("b02", edited))
	must(t, err)
	e.tools.screen = func(context.Context, proof.HelperScreenOptions) (proof.ScreenedSolution, error) {
		return proof.ScreenedSolution{Files: map[string][]byte{}, Records: []proof.SubLemmaScreenRecord{record}}, nil
	}
	if _, err := e.gate(ctx, sibling); err != nil {
		t.Fatal(err)
	}
	beforeGate := graphNode(&e.graph, "b02:base")
	if beforeGate == nil || beforeGate.NodeRevision != 2 || beforeGate.Status != "active" ||
		beforeGate.LeanStatementSHA256 != digest([]byte("True ∧ True")) || len(beforeGate.ObstructionIDs) != 0 {
		t.Fatal("gate did not repair sibling graph node", beforeGate)
	}
	// The repaired rev-2 statement differs from the stale rev-1 plan, so the
	// sibling branch still carries its old rev-1 obligation here.
	if sibling.plan.Nodes[0].NodeRevision != 1 {
		t.Fatal("sibling plan unexpectedly advanced", sibling.plan.Nodes[0])
	}
	checks := 0
	origCheck := e.tools.check
	e.tools.check = func(ctx context.Context, root, branch string, spec proof.SubLemmaCheckSpec) (proof.SubLemmaScreenRecord, error) {
		if branch == "b02" {
			checks++
		}
		return origCheck(ctx, root, branch, spec)
	}
	split := &splitRequest{BranchID: "b01", Parent: "base", Depth: 1}
	splitPlan := testPlan("split_sorry", testBranch("b01", testChildren("base", 2, "left", "right")...))
	must(t, e.commitPlan(ctx, splitPlan, split))
	if checks != 0 {
		t.Fatal("split re-screened unaffected sibling b02", checks)
	}
	afterGate := graphNode(&e.graph, "b02:base")
	if afterGate == nil || !reflect.DeepEqual(*afterGate, *beforeGate) {
		t.Fatal("split mutated sibling graph node", beforeGate, afterGate)
	}
	after := byBranch(artifact[proof.BlueprintPlan](t, r, blueprintPath).Branches)["b02"]
	if after.CanonicalDigest() != before.CanonicalDigest() || after.CriticReviewSHA256 != before.CriticReviewSHA256 || !reflect.DeepEqual(after.Nodes, before.Nodes) {
		t.Fatal("split changed sibling snapshot", before, after)
	}
	_, err = e.sealStop(interrupted, 0)
	must(t, err)
	releasePortfolioLease(t, e)
	if _, err := proof.VerifyProvenance(r.Dir, r.K.P); err != nil {
		t.Fatal(err)
	}
}

func TestProofCriticExhaustedRetryChecksCancelledContext(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	e := reservedPortfolio(t, r)
	baseCtx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	trigger := &deadlineTrigger{Context: t.Context(), done: make(chan struct{})}
	strategistCalls, criticCalls := 0, 0
	e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		switch req.Role {
		case "strategist":
			strategistCalls++
			if strategistCalls == 1 {
				return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True")), testBranch("b02", testNode("base", "True"))))
			}
			revised := testBranch("b01", testNode("base", "True"))
			revised.StrategySummary = "Revised strategy"
			return novelty.Canonical(testPlan("blueprint", revised, testBranch("b02", testNode("base", "True"))))
		case "critic":
			criticCalls++
			if criticCalls == 3 {
				appendScreenRevision(t, r, "b01", "base", "True ∧ True")
				trigger.expire()
				<-ctx.Done()
				return nil, ctx.Err()
			}
			return criticPASSReply(ctx, req)
		default:
			return nil, errors.New("unexpected role")
		}
	}
	must(t, e.strategize(baseCtx, "blueprint", nil))
	if criticCalls != 2 {
		t.Fatal("initial reviews", criticCalls)
	}
	ctx2, cancel2 := context.WithTimeout(trigger, time.Minute)
	defer cancel2()
	err := e.strategize(ctx2, "blueprint", nil)
	if !errors.Is(err, errCriticTransactionInterrupted) || errors.Is(err, context.DeadlineExceeded) || errors.Is(err, ErrGuardStop) {
		t.Fatalf("expected critic transaction interruption, got %v", err)
	}
	if strategistCalls != 2 || criticCalls != 3 {
		t.Fatal("unexpected calls", strategistCalls, criticCalls)
	}
	if fileExists(r.Path(criticReviewPath(1, "l01", 1))) != nil {
		t.Fatal("b01 revision review was not published")
	}
}

func TestProofCriticRealignRetryPreservesPublishedInterruption(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	e := reservedPortfolio(t, r)
	baseCtx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	trigger := &deadlineTrigger{Context: t.Context(), done: make(chan struct{})}
	strategistCalls, criticCalls := 0, 0
	e.tools.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		switch req.Role {
		case "strategist":
			strategistCalls++
			if strategistCalls == 1 {
				return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True")), testBranch("b02", testNode("base", "True"))))
			}
			revised := testBranch("b01", testNode("base", "True"))
			revised.StrategySummary = "Revised strategy"
			return novelty.Canonical(testPlan("blueprint", revised, testBranch("b02", testNode("base", "True"))))
		case "critic":
			criticCalls++
			if criticCalls == 3 {
				appendScreenRevision(t, r, "b02", "base", "True ∧ True")
				trigger.expire()
				<-ctx.Done()
				return nil, ctx.Err()
			}
			return criticPASSReply(ctx, req)
		default:
			return nil, errors.New("unexpected role")
		}
	}
	must(t, e.strategize(baseCtx, "blueprint", nil))
	if criticCalls != 2 {
		t.Fatal("initial reviews", criticCalls)
	}
	ctx2, cancel2 := context.WithTimeout(trigger, time.Minute)
	defer cancel2()
	err := e.strategize(ctx2, "blueprint", nil)
	if !errors.Is(err, errCriticTransactionInterrupted) || errors.Is(err, context.DeadlineExceeded) || errors.Is(err, ErrGuardStop) {
		t.Fatalf("expected critic transaction interruption, got %v", err)
	}
	if strategistCalls != 2 || criticCalls != 3 {
		t.Fatal("unexpected calls", strategistCalls, criticCalls)
	}
	if fileExists(r.Path(criticReviewPath(1, "l01", 1))) != nil {
		t.Fatal("b01 revision review was not published")
	}
	launches := 0
	for _, entry := range engineLedger(t, r) {
		if entry.Event == "worker_launched" && entry.Role == "critic" {
			launches++
		}
	}
	if launches != 3 {
		t.Fatal("expired retry launched a critic", launches)
	}
}

func TestProofCriticDeadlineAfterPublicationInterrupts(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	admit(t, r)
	svc := testServices(t, r)
	trigger := &deadlineTrigger{Context: context.Background(), done: make(chan struct{})}
	strategistCalls, criticCalls := 0, 0
	finding := proof.CriticFinding{Category: "logic_gap", Severity: "major", NodeID: "base", Detail: "Clarify."}
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		switch req.Role {
		case "strategist":
			strategistCalls++
			if strategistCalls == 1 {
				return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True"))))
			}
			trigger.expire()
			<-ctx.Done()
			return nil, ctx.Err()
		case "critic":
			criticCalls++
			return criticReplyJSON(t, "REVISE_SKETCH", finding), nil
		default:
			return nil, errors.New("unexpected role")
		}
	}
	_, err := runEngine(trigger, proofOptions(r, ""), svc, time.Minute)
	if !errors.Is(err, errCriticTransactionInterrupted) || errors.Is(err, context.DeadlineExceeded) || errors.Is(err, ErrGuardStop) {
		t.Fatalf("expected critic transaction interruption, got %v", err)
	}
	if criticCalls != 1 || fileExists(r.Path(criticReviewPath(1, "l01", 0))) != nil || fileExists(r.Path(blueprintPath)) == nil || fileExists(r.Path(provenancePath)) == nil {
		t.Fatal("unexpected durable state after deadline", criticCalls)
	}
	e := reopenPortfolio(t, r)
	must(t, e.reconcileOrphanCriticReviews())
	if fileExists(r.Path(blueprintPath)) == nil {
		t.Fatal("unexpected blueprint plan after deadline")
	}
	_, err = e.sealStop(interrupted, 0)
	must(t, err)
	releasePortfolioLease(t, e)
	p, err := proof.VerifyProvenance(r.Dir, r.K.P)
	must(t, err)
	if p.Status != interrupted {
		t.Fatal(p)
	}
}
