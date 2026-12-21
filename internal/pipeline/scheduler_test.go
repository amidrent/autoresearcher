package pipeline

import (
	"errors"
	"math"
	"slices"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/proof"
)

func attempt(sorry, credit int, messages ...string) observation {
	return observation{scan: screen{fingerprint: "attempt", sorry: sorry}, newCredit: credit, messages: messages}
}

func TestSchedulerLocalBestAndTotalOrder(t *testing.T) {
	t.Parallel()
	b := newBranch("b02")
	if b.observe(observation{}) || b.best != math.MaxInt || b.pruneReason != "" {
		t.Fatal("empty attempt credited or pruned", b)
	}
	if !b.observe(attempt(6, 0, "E1: left")) || b.best != 6 || b.stalled != 0 {
		t.Fatal("finite first attempt not credited", b)
	}
	if !b.observe(attempt(3, 1, "E2: different")) || b.score != 4*3+6+2 || b.credit != 1 {
		t.Fatal("wrong score", b)
	}
	if b.observe(attempt(4, 0)) || b.stalled != 1 || b.score != -3 || b.pruneReason != "" {
		t.Fatal(b)
	}
	if b.observe(attempt(3, 0)) || b.score != 4 || b.stalled != 0 || b.best != 3 {
		t.Fatal("regaining old best was epoch progress", b)
	}
	if !b.observe(attempt(4, 1)) || b.score != 6 || b.credit != 2 {
		t.Fatal("lost Vault-only progress", b)
	}
	if b.observe(attempt(4, 0)) || b.pruneReason != "" {
		t.Fatal("empty error signature pruned on first stall")
	}
	if b.observe(attempt(4, 0)) || b.pruneReason != "stalled_checks" || b.score != -6 {
		t.Fatal("missing two-check prune", b)
	}
	a, c := newBranch("b01"), newBranch("b03")
	for _, f := range []*branch{a, b, c} {
		f.score = 4
		f.current = 2
		f.credit = 1
	}
	if rankBranches(a, b) >= 0 || rankBranches(b, c) >= 0 {
		t.Fatal("ID tie-break")
	}
	c.credit++
	if rankBranches(c, a) >= 0 {
		t.Fatal("total Vault credit tie-break")
	}
	c.current++
	if rankBranches(a, c) >= 0 {
		t.Fatal("current sorry tie-break")
	}
	c.score++
	if rankBranches(c, a) >= 0 {
		t.Fatal("score tie-break")
	}
}

func TestSchedulerNormalizedDiagnosticsAndEarlyPrune(t *testing.T) {
	t.Parallel()
	first := []string{"Solution/Left.lean:33:8: E2: missing argument", "E1:   failed at line 7"}
	other := []string{"E1: failed at line 81", "Scratch/R.lean:1:52: E2: missing    argument"}
	if errorSignature(first) != errorSignature(other) || errorSignature(nil) != "" || errorSignature([]string{"X.lean:3:7:"}) != "" {
		t.Fatal(errorSignature(first), errorSignature(other))
	}
	b := newBranch("b01")
	b.observe(attempt(4, 0, first...))
	b.observe(attempt(4, 0, other...))
	if b.pruneReason != "repeated_error" || b.stalled != 1 || b.score != -3 {
		t.Fatal(b)
	}
	for _, o := range []observation{attempt(3, 0, first...), attempt(4, 1, first...)} {
		b = newBranch("b01")
		b.observe(attempt(4, 0, first...))
		if !b.observe(o) || b.pruneReason != "" {
			t.Fatal("progress incorrectly pruned")
		}
	}
}

func TestSchedulerCapsAndReallocation(t *testing.T) {
	t.Parallel()
	for _, mode := range []string{admission.Standard, admission.Moonshot} {
		s := newScheduler(mode)
		limit := 2
		if mode == admission.Moonshot {
			limit = 3
		}
		all := []proof.BlueprintBranch{{BranchID: "b01"}, {BranchID: "b02"}, {BranchID: "b03"}, {BranchID: "b04"}}
		must(t, s.checkAllocation(all[:limit]))
		for _, invalid := range [][]proof.BlueprintBranch{nil, all[:limit+1], all[1:2], {{BranchID: "../out"}}, {{BranchID: "fast_pass"}}} {
			if s.checkAllocation(invalid) == nil {
				t.Fatal("unauthorized branch allocation", invalid)
			}
		}
		a, b := newBranch("b01"), newBranch("b02")
		s.active[a.id()], s.active[b.id()], s.allocated = a, b, 2
		b.observe(attempt(2, 1))
		if s.ranked()[0] != b || s.allowance(b.id(), time.Minute, 2) != 2*s.allowance(a.id(), time.Minute, 2) {
			t.Fatal("no leader reallocation")
		}
		delete(s.active, a.id())
		if s.checkAllocation(all[:1]) == nil {
			t.Fatal("retired branch reactivated")
		}
		delete(s.active, b.id())
		if !slices.Equal(s.slots(), []string{"b03"}) || s.checkAllocation(all[2:]) == nil {
			t.Fatal("unbounded replacement")
		}
		must(t, s.checkAllocation(all[2:3]))
	}
}

func TestCanonicalVaultAdjudication(t *testing.T) {
	t.Parallel()
	for _, order := range [][]string{{"b03", "b02", "b01"}, {"b02", "b01", "b03"}, {"b01", "b02", "b03"}} {
		var arrivals []*branch
		for _, id := range order {
			arrivals = append(arrivals, newBranch(id))
		}
		var visits []string
		must(t, adjudicate(arrivals, func(b *branch) error {
			// The Vault awards one credit for an identical source digest.
			credit := 0
			if len(visits) == 0 {
				credit = 1
			}
			b.observe(attempt(4, credit))
			visits = append(visits, b.id())
			return nil
		}))
		slices.SortFunc(arrivals, rankBranches)
		if !slices.Equal(visits, []string{"b01", "b02", "b03"}) || arrivals[0].id() != "b01" || arrivals[0].credit != 1 || arrivals[1].credit+arrivals[2].credit != 0 {
			t.Fatal(visits, arrivals)
		}
	}
}

func TestHintStructuralBinding(t *testing.T) {
	t.Parallel()
	b := testBranch("b01", testNode("a", "True"), testNode("b", "1 = 1"), testNode("c", "2 = 2"))
	b.Nodes[2].Deps = []string{"a", "b"}
	for _, tc := range []struct {
		edit  string
		valid bool
	}{
		{"strategy_summary", false}, {"revision_only", false}, {"solver_only", false}, {"node_order", false}, {"tactic", true}, {"statement", true}, {"deps", true}, {"added", true}, {"removed", true}, {"active_set", true},
	} {
		t.Run(tc.edit, func(t *testing.T) {
			next := b
			next.Nodes = slices.Clone(b.Nodes)
			switch tc.edit {
			case "strategy_summary":
				next.StrategySummary = "Try a different approach"
			case "revision_only":
				next.Nodes[0].NodeRevision++
			case "solver_only":
				next.Nodes[0].FalsifySpec.Kind = "sympy"
			case "node_order":
				next.Nodes[0], next.Nodes[1] = next.Nodes[1], next.Nodes[0]
			case "tactic":
				next.Nodes[0].TacticFamily = "linarith"
			case "statement":
				next.Nodes[0].LeanStatement = "0 = 0"
			case "deps":
				next.Nodes[2].Deps = []string{"b", "a"}
			case "added":
				next.Nodes = append(next.Nodes, testNode("d", "True"))
			case "removed":
				next.Nodes = next.Nodes[:2]
			}
			p := testPlan("hint_triage", next)
			if tc.edit == "active_set" {
				p.Branches = append(p.Branches, testBranch("b02", testNode("extra", "True")))
			}
			p.HintPlanBindings = []proof.HintPlanBinding{{HintID: "h", Action: "pivot_branch", BranchID: b.BranchID}}
			p.AcknowledgedHintIDs = []string{"h"}
			err := validateHintBindings([]proof.BlueprintBranch{b}, p, []string{"h"})
			if (err == nil) != tc.valid || !tc.valid && err.Error() != "pivot_no_structural_change" {
				t.Fatal(err)
			}
			if validateHintBindings([]proof.BlueprintBranch{b}, p, nil) == nil {
				t.Fatal("undelivered hint acknowledged")
			}
		})
	}
	p := testPlan("hint_triage", b)
	p.AcknowledgedHintIDs = []string{"h"}
	for _, action := range []string{"spawn_branch", "augment_constraints"} {
		p.HintPlanBindings = []proof.HintPlanBinding{{HintID: "h", Action: action, BranchID: "b01"}}
		if validateHintBindings([]proof.BlueprintBranch{b}, p, []string{"h"}) == nil {
			t.Fatal(action)
		}
		must(t, validateHintBindings(nil, p, []string{"h"}))
	}
	p.HintPlanBindings = nil
	if validateHintBindings(nil, p, []string{"h"}) == nil {
		t.Fatal("unbound ACK")
	}
}

func TestV4ExecutableConstraintsAndVendoredBaseline(t *testing.T) {
	if !addedPremise(testNode("x", "∀ (x : ℕ), x = x"), testNode("x", "∀ (x : ℕ), x > 0 → x = x")) {
		t.Fatal("real added Lean premise rejected")
	}
	if addedPremise(testNode("x", "∀ (x : ℕ), x = x"), testNode("x", "∀ (x : ℕ), x > 0 → x < 1")) {
		t.Fatal("changed conclusion called an added premise")
	}
	const path = "Solution/Vault/base.lean"
	files := map[string][]byte{path: []byte("theorem base : True := trivial\n")}
	if scan := branchScan(files, map[string]string{path: digest(files[path])}); scan.ready() || scan.fingerprint != "" {
		t.Fatal("controller copied Vault credited as new progress", scan)
	}
	files["Solution/Main.lean"] = []byte("theorem task : True := by sorry\n")
	if scan := branchScan(files, map[string]string{path: digest(files[path])}); scan.sorry != 1 || scan.fingerprint == "" {
		t.Fatal(scan)
	}
}

func TestSchedulerDAGAndRecursiveBounds(t *testing.T) {
	t.Parallel()
	b := newBranch("b01")
	b.plan = testBranch(b.id(), testNode("base", "True"))
	children := testChildren("base", 2, "left", "right")
	for _, bad := range [][]proof.BlueprintNode{nil, children[:1], append(slices.Clone(children), children...), testChildren("unknown", 2, "x", "y"), testChildren("base", 3, "x", "y")} {
		if _, err := splitPlan(b, "base", bad); err == nil {
			t.Fatal("invalid split accepted", bad)
		}
	}
	plan, err := splitPlan(b, "base", children)
	must(t, err)
	if len(b.plan.Nodes[0].Deps) != 0 || !slices.Equal(plan.Nodes[0].Deps, []string{"left", "right"}) {
		t.Fatal("split preview mutated committed plan")
	}
	b.splits["base"] = 2
	if _, err := splitPlan(b, "base", children); err == nil {
		t.Fatal("third split")
	}
	b.plan = plan
	b.plan, err = splitPlan(b, "left", testChildren("left", 3, "ll", "lr"))
	must(t, err)
	if _, err := splitPlan(b, "ll", testChildren("ll", 4, "a", "b")); err == nil {
		t.Fatal("depth four")
	}
	e := &proofEngine{controller: &controller{run: &run{problem: admission.Problem{TargetDecl: "reflexive"}, challenge: []byte(challenge)}}, mode: portfolio}
	e.graph = e.newGraph()
	e.graph.GraphVersion, e.graph.CheckpointEvent = 1, "intake"
	g, err := e.planGraph([]proof.BlueprintBranch{b.plan})
	must(t, err)
	if !slices.Equal(graphNode(&g, "b01:left").Deps, []string{"b01:ll", "b01:lr"}) {
		t.Fatal("wrong prerequisite direction")
	}
	b.plan.Nodes[3].Deps = []string{"base"}
	if _, err := e.planGraph([]proof.BlueprintBranch{b.plan}); !errors.Is(err, proof.ErrInvalid) {
		t.Fatal("recursive cycle", err)
	}
}

func TestSchedulerLineageAssignmentAndSiblingPreservation(t *testing.T) {
	t.Parallel()
	s := newScheduler(admission.Moonshot)
	plans := []proof.BlueprintBranch{{BranchID: "b02"}, {BranchID: "b01"}}
	must(t, s.assignLineages(plans))
	got := map[string]string{}
	for _, p := range plans {
		got[p.BranchID] = p.LineageID
	}
	if got["b01"] != "l01" || got["b02"] != "l02" {
		t.Fatal("unexpected initial lineages", got)
	}
	b1, b2 := newBranch("b01"), newBranch("b02")
	b1.plan.LineageID, b2.plan.LineageID = "l01", "l02"
	s.active["b01"], s.active["b02"], s.allocated = b1, b2, 2
	delete(s.active, "b01")
	plans = []proof.BlueprintBranch{{BranchID: "b03"}, {BranchID: "b02"}}
	must(t, s.assignLineages(plans))
	got = map[string]string{}
	for _, p := range plans {
		got[p.BranchID] = p.LineageID
	}
	if got["b02"] != "l02" || got["b03"] != "l01" {
		t.Fatal("replacement did not inherit freed slot or touched sibling", got)
	}
	b3 := newBranch("b03")
	b3.plan.LineageID = "l01"
	s.active["b03"], s.allocated = b3, 3
	delete(s.active, "b03")
	plans = []proof.BlueprintBranch{{BranchID: "b04"}, {BranchID: "b02"}}
	must(t, s.assignLineages(plans))
	if plans[0].BranchID == "b04" && plans[0].LineageID != "l01" || plans[1].LineageID != "l02" {
		t.Fatal("recursive replacement lineage", plans)
	}
}

func TestSchedulerDirectSwapReclaimsActiveLineage(t *testing.T) {
	t.Parallel()
	s := newScheduler(admission.Moonshot)
	b1, b2 := newBranch("b01"), newBranch("b02")
	b1.plan.LineageID, b2.plan.LineageID = "l01", "l02"
	s.active["b01"], s.active["b02"], s.allocated = b1, b2, 2
	// b01 is still active while the direct swap preview assigns lineages.
	plans := []proof.BlueprintBranch{{BranchID: "b02"}, {BranchID: "b03"}}
	must(t, s.assignLineages(plans))
	got := map[string]string{}
	for _, p := range plans {
		got[p.BranchID] = p.LineageID
	}
	if got["b02"] != "l02" || got["b03"] != "l01" || len(s.freeLineages) != 0 {
		t.Fatal("direct swap did not reclaim active lineage", got, s.freeLineages)
	}

	// Seeding from an already committed active plan must not duplicate slots.
	s2 := newScheduler(admission.Moonshot)
	c1 := newBranch("b01")
	c1.plan.LineageID = "l01"
	s2.active["b01"], s2.allocated = c1, 1
	seeded := []proof.BlueprintBranch{{BranchID: "b01"}, {BranchID: "b02"}}
	must(t, s2.assignLineages(seeded))
	if seeded[0].LineageID != "l01" || seeded[1].LineageID != "l02" {
		t.Fatal("active lineage seed collided", seeded)
	}
}

func TestSchedulerRepeatedPreviewAndRevisionLineagesStayUnique(t *testing.T) {
	t.Parallel()
	assign := func(t *testing.T, s *scheduler, ids ...string) map[string]string {
		t.Helper()
		plans := make([]proof.BlueprintBranch, len(ids))
		for i, id := range ids {
			plans[i] = proof.BlueprintBranch{BranchID: id}
		}
		must(t, s.assignLineages(plans))
		got := map[string]string{}
		seen := map[string]string{}
		for _, p := range plans {
			if p.LineageID == "" {
				t.Fatalf("missing lineage for %s", p.BranchID)
			}
			if prior, dup := seen[p.LineageID]; dup {
				t.Fatalf("duplicate lineage %s for %s and %s", p.LineageID, prior, p.BranchID)
			}
			seen[p.LineageID] = p.BranchID
			got[p.BranchID] = p.LineageID
		}
		freeCount := map[string]int{}
		for _, l := range s.freeLineages {
			freeCount[l]++
			if freeCount[l] > 1 {
				t.Fatalf("duplicate free lineage %s", l)
			}
			if _, assigned := seen[l]; assigned {
				t.Fatalf("free lineage %s also assigned in %v", l, got)
			}
		}
		return got
	}

	t.Run("repeated-preview", func(t *testing.T) {
		s := newScheduler(admission.Moonshot)
		b1, b2 := newBranch("b01"), newBranch("b02")
		b1.plan.LineageID, b2.plan.LineageID = "l01", "l02"
		s.active["b01"], s.active["b02"], s.allocated = b1, b2, 2
		first := assign(t, &s, "b02", "b03")
		second := assign(t, &s, "b02", "b03")
		for id, lineage := range first {
			if second[id] != lineage {
				t.Fatalf("repeated preview changed lineage for %s: %s vs %s", id, lineage, second[id])
			}
		}
		assign(t, &s, "b03", "b04")
	})

	t.Run("revision-swap", func(t *testing.T) {
		s := newScheduler(admission.Moonshot)
		b1, b2 := newBranch("b01"), newBranch("b02")
		b1.plan.LineageID, b2.plan.LineageID = "l01", "l02"
		s.active["b01"], s.active["b02"], s.allocated = b1, b2, 2
		if got := assign(t, &s, "b02", "b03"); got["b03"] != "l01" {
			t.Fatalf("preview did not free b01 lineage: %v", got)
		}
		assign(t, &s, "b01", "b03")
	})
}

func TestSchedulerEchoedLineageIDsAreReset(t *testing.T) {
	t.Parallel()
	s := newScheduler(admission.Moonshot)
	b1, b2 := newBranch("b01"), newBranch("b02")
	b1.plan.LineageID, b2.plan.LineageID = "l01", "l02"
	s.active["b01"], s.active["b02"], s.allocated = b1, b2, 2
	preview := []proof.BlueprintBranch{{BranchID: "b02"}, {BranchID: "b03"}}
	must(t, s.assignLineages(preview))
	if preview[0].LineageID != "l02" || preview[1].LineageID != "l01" {
		t.Fatal("unexpected preview lineages", preview)
	}
	// The Strategist echoes the same lineage on both revised branches. The
	// controller must clear both and assign unique authoritative lineages.
	revision := []proof.BlueprintBranch{
		{BranchID: "b01", LineageID: "l01"},
		{BranchID: "b03", LineageID: "l01"},
	}
	must(t, s.assignLineages(revision))
	if revision[0].LineageID != "l02" || revision[1].LineageID != "l01" {
		t.Fatal("controller did not override echoed lineages", revision)
	}
	fresh := newScheduler(admission.Moonshot)
	freshPlans := []proof.BlueprintBranch{{BranchID: "b01", LineageID: "l01"}}
	must(t, fresh.assignLineages(freshPlans))
	if freshPlans[0].LineageID != "l01" {
		t.Fatal("fresh controller lineage assignment failed", freshPlans)
	}
}
