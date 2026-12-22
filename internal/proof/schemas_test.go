package proof

import (
	"bytes"
	"crypto/ed25519"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"autoresearcher/internal/novelty"
)

const testTime = "2026-12-01T12:00:00Z"

func canonical(t testing.TB, v any) []byte {
	t.Helper()
	raw, err := novelty.Canonical(v)
	must(t, err)
	return raw
}
func sampleGraph() ProofGraph {
	return ProofGraph{SchemaVersion: ProofGraphSchema, GraphVersion: 1, CheckpointEvent: "initial", Phase: "fast_pass", MaxConcurrentLeanProcs: 2,
		Nodes: []ProofNode{{LeanNode: LeanNode{ID: "target", Name: "target", Kind: "theorem", Deps: []string{"fact"}}, NodeRevision: 1, LeanStatementSHA256: digest([]byte("True")), Status: "proposed", UpdatedUTC: testTime},
			{LeanNode: LeanNode{ID: "fact", Name: "fact", Kind: "lemma", Deps: []string{}}, NodeRevision: 1, LeanStatementSHA256: digest([]byte("1 = 1")), Depth: 1, ParentNodeID: "target", Status: "proposed", BranchID: "fast_pass", UpdatedUTC: testTime}}}
}

func TestGraphClosedAndPrerequisiteDirected(t *testing.T) {
	g := sampleGraph()
	raw := canonical(t, g)
	var got ProofGraph
	must(t, Decode(raw, &got))
	for _, pair := range [][2]string{
		{`"graph_version":1`, `"graph_version":0`}, {`"graph_version":1`, `"graph_version":1,"x":0`},
		{`"node_revision":1,`, ``}, {`"node_revision":1`, `"node_revision":0`}, {`"deps":[]`, `"deps":null`},
		{`"deps":[]`, `"deps":["target"]`}, {`"deps":["fact"]`, `"deps":["missing"]`},
		{`"lean_statement_sha256":`, `"unknown":`}, {`"max_concurrent_lean_procs":2`, `"max_concurrent_lean_procs":4`},
	} {
		bad := bytes.Replace(raw, []byte(pair[0]), []byte(pair[1]), 1)
		if Decode(bad, &ProofGraph{}) == nil {
			t.Fatal("accepted invalid graph", pair)
		}
	}
	g.Nodes[1].Status = "falsified"
	must(t, g.Validate())
	g.Nodes[1].LeanStatementSHA256 = ""
	if g.Validate() == nil {
		t.Fatal("unbound falsified node")
	}
}

func TestStudioProjectionAtThreeCheckpoints(t *testing.T) {
	root := t.TempDir()
	g := sampleGraph()
	idx, err := g.ProjectLeanIndex(root)
	must(t, err)
	if len(idx.Nodes) != 0 || len(idx.Sources) != 0 {
		t.Fatal("invented unmaterialized source")
	}
	versions := []string{digest(canonical(t, g))}
	const helper = "import Challenge\nnamespace Solution.Vault.base\nlemma fact : 1 = 1 := by\n  rfl\nend Solution.Vault.base\n"
	g.GraphVersion++
	g.CheckpointEvent = "vault_verified"
	n := &g.Nodes[1]
	n.File, n.LiveSourcePath = "Solution/Vault/base.lean", "04_proof/lemma_vault/base.lean"
	n.SourceSHA256, n.Start, n.End, n.Status = digest([]byte(helper)), 3, 4, "verified"
	writeTest(t, filepath.Join(root, n.LiveSourcePath), []byte(helper))
	project := func() LeanIndex {
		t.Helper()
		raw := canonical(t, g)
		if slices.Contains(versions, digest(raw)) {
			t.Fatal("duplicate checkpoint")
		}
		versions = append(versions, digest(raw))
		var disk ProofGraph
		must(t, Decode(raw, &disk))
		idx, err := disk.ProjectLeanIndex(root)
		must(t, err)
		lines := strings.Split(idx.Sources[n.File], "\n")
		if idx.Sources[n.File] != helper || strings.Join(lines[n.Start-1:n.End], "\n") != "lemma fact : 1 = 1 := by\n  rfl" {
			t.Fatal("Studio path or line drift")
		}
		return idx
	}
	if idx := project(); len(idx.Nodes) != 1 || idx.Nodes[0].ID != "fact" {
		t.Fatal("live helper projection")
	}
	g.GraphVersion++
	g.CheckpointEvent, g.Phase = "promotion", "verified"
	n.LiveSourcePath = "04_proof/" + n.File
	writeTest(t, filepath.Join(root, n.LiveSourcePath), []byte(helper))
	main := &g.Nodes[0]
	main.File, main.LiveSourcePath = "Solution/Main.lean", "04_proof/Solution/Main.lean"
	body := []byte("import Solution.Vault.base\ntheorem target : True := trivial\n")
	main.SourceSHA256, main.Start, main.End, main.Status = digest(body), 2, 2, "verified"
	writeTest(t, filepath.Join(root, main.LiveSourcePath), body)
	idx = project()
	if len(idx.Nodes) != 2 || idx.Nodes[0].Deps[0] != "fact" || len(versions) != 3 {
		t.Fatal("lost prerequisite or checkpoint")
	}
	main.End = 3
	if _, err := g.ProjectLeanIndex(root); err == nil {
		t.Fatal("phantom terminal line")
	}
	main.End = 2
	must(t, os.WriteFile(filepath.Join(root, main.LiveSourcePath), []byte("tamper\n"), 0600))
	if _, err := g.ProjectLeanIndex(root); err == nil {
		t.Fatal("tampered source")
	}
	main.LiveSourcePath = "04_proof/../01_intake/Challenge.lean"
	if g.Validate() == nil {
		t.Fatal("source escape")
	}
}

// Shared Wave 2 / Wave 3 vector. The wire digests below were generated
// independently with sorted compact UTF-8 JSON, deleting the event key first.
// The inert fixture script is pinned only for the duration of each offline test.
func vectorIntent(t *testing.T) ColabEgressRecord {
	t.Helper()
	previous := colabWorkerScriptSHA256
	colabWorkerScriptSHA256 = digest([]byte("print(0)\n"))
	t.Cleanup(func() { colabWorkerScriptSHA256 = previous })
	return ColabEgressRecord{
		SchemaVersion: ColabEgressSchema, Phase: "intent", RunID: "run", Epoch: 1, SessionName: "ar-leaf-run00001-call0001",
		CallID: "call0001", BranchID: "b01", NodeID: "leaf", NodeRevision: 1, LeafDecl: "Solution.Main.t0", GoalSHA256: digest([]byte("True")),
		AllowColabProver: true, AuthorizationSource: "intake_opt_in", SanitizedOK: true, PromptSHA256: digest([]byte("{}")), WorkerScriptSHA256: colabWorkerScriptSHA256,
		ModelRepo: "Goedel-LM/Goedel-Prover-V2-8B", ModelRevisionSHA: "dfd02e6271a58375dfbf3ece0175277cf6b6a89a", GPU: "L4", EffectiveDtype: "fp8_per_tensor",
		TimestampUTC: "2026-12-01T11:59:40Z",
	}
}

func vectorReceipt(r ColabEgressRecord) LeafAuditReceipt {
	return LeafAuditReceipt{
		SchemaVersion: LeafAuditReceiptSchema, RunID: r.RunID, CallID: r.CallID, Round: r.Round, BranchID: r.BranchID,
		NodeID: r.NodeID, NodeRevision: r.NodeRevision, LeafDecl: r.LeafDecl, GoalSHA256: r.GoalSHA256,
		CandidateIndex: 0, CandidateSHA256: digest([]byte("trivial")), AssembledFile: "Solution/Main.lean",
		AssembledFileSHA256: digest([]byte("theorem t0 : True := trivial -- 1\n")), SorryBefore: 1, SorryAfter: 0,
		IsolatedPassed: true, AssembledPassed: true, Axioms: []string{}, ModelRepo: r.ModelRepo, ModelRevisionSHA: r.ModelRevisionSHA,
		GPU: r.GPU, EffectiveDtype: r.EffectiveDtype, VerifiedUTC: testTime,
	}
}

func vectorComplete(r ColabEgressRecord, receipt string) ColabEgressRecord {
	r.Phase, r.TimestampUTC, r.ElapsedMS = "complete", testTime, 20000
	r.CandidatesReturned, r.CandidatesAttemptedCompile = 16, 1
	if receipt != "" {
		r.CandidatesVerified, r.SelectedCandidateIndex, r.LocalAuditReceiptSHA256 = 1, new(int), receipt
	}
	r.EgressEventSHA256 = r.EventDigest()
	return r
}

func vectorSettlement(r ColabEgressRecord) ColabEgressRecord {
	settled := ColabEgressRecord{
		SchemaVersion: ColabEgressSchema, Phase: "session_settled", RunID: r.RunID, Epoch: r.Epoch, SessionName: r.SessionName,
		AllowColabProver: true, AuthorizationSource: r.AuthorizationSource, ModelRepo: r.ModelRepo, ModelRevisionSHA: r.ModelRevisionSHA,
		GPU: r.GPU, EffectiveDtype: r.EffectiveDtype, SessionStartedUTC: "2026-12-01T11:59:00Z", SessionStoppedUTC: "2026-12-01T12:00:00.000000001Z",
		ElapsedSec: 61, ConservativeRateMCUPerHr: 3000, StartBalanceMCU: 100000, StopBalanceMCU: 99980, SessionCUMilli: 51,
		TimestampUTC: "2026-12-01T12:00:01Z",
	}
	settled.EgressEventSHA256 = settled.EventDigest()
	return settled
}

func vectorAttribution(r ColabEgressRecord, calls int, bindings ...VerifiedLeafBinding) OpenProverAttribution {
	return OpenProverAttribution{ModelID: r.ModelRepo, ModelRevisionSHA: r.ModelRevisionSHA, GPU: r.GPU, EffectiveDtype: r.EffectiveDtype,
		Calls: calls, CumulativeCUMilli: r.SessionCUMilli, CumulativeCU: float64(r.SessionCUMilli) / 1000,
		VerifiedLeaves: len(bindings), VerifiedLeafBindings: append([]VerifiedLeafBinding{}, bindings...)}
}

func TestColabInferenceRequiresInstalledWorkerPin(t *testing.T) {
	intent := vectorIntent(t)
	colabWorkerScriptSHA256 = ""
	if intent.Validate() == nil || vectorComplete(intent, "").Validate() == nil {
		t.Fatal("the run cannot supply its own trusted worker pin")
	}
	// Teardown before inference remains independently verifiable.
	settled := vectorSettlement(intent)
	settled.EffectiveDtype = "uninitialized"
	settled.EgressEventSHA256 = settled.EventDigest()
	must(t, settled.Validate())
}

func TestSchemasColabCascadeAndWorkerMigration(t *testing.T) {
	i := vectorIntent(t)
	colabWorkerScriptSHA256 = ColabWorkerScriptSHA256
	i.WorkerScriptSHA256 = colabLegacyW2WorkerScriptSHA256
	must(t, i.Validate())
	must(t, vectorComplete(i, "").Validate())
	d, err := PinDir(t.TempDir())
	must(t, err)
	defer d.Close()
	mixed := i
	mixed.WorkerScriptSHA256 = ColabWorkerScriptSHA256
	if _, err := replayColabRecords(d, []ColabEgressRecord{i, vectorComplete(mixed, "")}); err == nil {
		t.Fatal("mixed worker pins")
	}
	for _, tc := range []struct {
		gpu, reason string
		ok          bool
	}{
		{"H100", "", true}, {"A100", "", true}, {"H100", "tier_32b_capacity_503", false}, {"A100", "tier_8b_capacity_503", false},
		{"L4", "", true}, {"L4", "tier_32b_capacity_503", true}, {"L4", "tier_32b_unverified_preflight", true}, {"L4", "tier_8b_capacity_503", false},
		{"T4", "", false}, {"T4", "tier_32b_capacity_503", false}, {"T4", "tier_8b_capacity_503", true}, {"G4", "", false},
	} {
		if validGPUCascadeReason(tc.gpu, tc.reason) != tc.ok {
			t.Fatal(tc)
		}
	}
	model := pinnedMatrix.Models["kimina_rl_1_7b"]
	i.ModelRepo, i.ModelRevisionSHA, i.GPU, i.EffectiveDtype = model.HFRepo, model.HFRevisionSHA, "T4", "float16"
	i.GPUCascadeReason = "tier_8b_capacity_503"
	if i.Validate() == nil || vectorComplete(i, "").Validate() == nil {
		t.Fatal("legacy T4 inference")
	}
	i.WorkerScriptSHA256 = ColabWorkerScriptSHA256
	must(t, i.Validate())
	must(t, vectorComplete(i, "").Validate())
	s := vectorSettlement(i)
	s.GPUCascadeReason = i.GPUCascadeReason
	s.ConservativeRateMCUPerHr = 1500
	s.EffectiveDtype = "uninitialized"
	s.EgressEventSHA256 = s.EventDigest()
	raw := canonical(t, s)
	must(t, Decode(raw, &ColabEgressRecord{}))
	if bytes.Contains(raw, []byte("worker_script_sha256")) || Decode(append([]byte(`{"worker_script_sha256":"",`), raw[1:]...), &ColabEgressRecord{}) == nil {
		t.Fatal("settlement must omit worker key")
	}
	s.WorkerScriptSHA256 = ColabWorkerScriptSHA256
	s.EgressEventSHA256 = s.EventDigest()
	if s.Validate() == nil {
		t.Fatal("settlement worker pin")
	}
	i.GPUCascadeReason = ""
	if i.Validate() == nil {
		t.Fatal("missing T4 reason")
	}
}

func TestColabEgressStrictWire(t *testing.T) {
	intent := vectorIntent(t)
	audit := vectorReceipt(intent)
	complete := vectorComplete(intent, canonicalDigest(audit))
	settled := vectorSettlement(intent)
	orphan := intent
	orphan.Phase, orphan.OrphanReceiptSHA256 = "interrupted", canonicalDigest(audit)
	orphan.EgressEventSHA256 = orphan.EventDigest()
	for _, row := range []ColabEgressRecord{intent, complete, settled, orphan, vectorComplete(intent, "")} {
		raw := canonical(t, row)
		must(t, Decode(raw, &ColabEgressRecord{}))
		if Decode(append([]byte(`{"unknown":1,`), raw[1:]...), &ColabEgressRecord{}) == nil {
			t.Fatal("unknown member", row.Phase)
		}
		if row.Phase != "intent" {
			var fields map[string]any
			must(t, novelty.Decode(raw, &fields))
			delete(fields, "egress_event_sha256")
			if row.EventDigest() != digest(canonical(t, fields)) {
				t.Fatal("self reference was not omitted", row.Phase)
			}
		}
	}
	if bytes.Contains(canonical(t, audit), []byte("egress_event_sha256")) || bytes.Contains(canonical(t, intent), []byte(`"round"`)) ||
		!bytes.Contains(canonical(t, complete), []byte(`"selected_candidate_index":0`)) {
		t.Fatal("cyclic receipt or wrong omitzero projection")
	}
	for _, tc := range []struct {
		row    ColabEgressRecord
		mutate func(*ColabEgressRecord)
	}{
		{intent, func(r *ColabEgressRecord) { r.EgressEventSHA256 = r.EventDigest() }},
		{intent, func(r *ColabEgressRecord) { r.PromptSHA256 = "" }},
		{intent, func(r *ColabEgressRecord) { r.WorkerScriptSHA256 = digest(nil) }},
		{intent, func(r *ColabEgressRecord) { r.SanitizedOK = false }},
		{intent, func(r *ColabEgressRecord) { r.BranchID = "fast_pass" }},
		{intent, func(r *ColabEgressRecord) { r.SessionName += "1" }},
		{intent, func(r *ColabEgressRecord) { r.EffectiveDtype = "uninitialized" }},
		{complete, func(r *ColabEgressRecord) { r.SessionCUMilli = 1 }},
		{complete, func(r *ColabEgressRecord) { r.Round = 4 }},
		{complete, func(r *ColabEgressRecord) { r.SelectedCandidateIndex = nil }},
		{complete, func(r *ColabEgressRecord) { idx := 16; r.SelectedCandidateIndex = &idx }},
		{complete, func(r *ColabEgressRecord) { r.OrphanReceiptSHA256 = digest(nil) }},
		{complete, func(r *ColabEgressRecord) { r.CandidatesStaticallyRejected = 16 }},
		{orphan, func(r *ColabEgressRecord) { r.CandidatesReturned = 1 }},
		{orphan, func(r *ColabEgressRecord) { r.LocalAuditReceiptSHA256 = digest(nil) }},
		{settled, func(r *ColabEgressRecord) { r.CallID = intent.CallID }},
		{settled, func(r *ColabEgressRecord) { r.ConservativeRateMCUPerHr-- }},
		{settled, func(r *ColabEgressRecord) { r.ElapsedSec-- }},
		{settled, func(r *ColabEgressRecord) { r.SessionCUMilli-- }},
		{settled, func(r *ColabEgressRecord) { r.StopBalanceMCU = 99000 }},
		{settled, func(r *ColabEgressRecord) { r.StartBalanceMCU = -1 }},
		{settled, func(r *ColabEgressRecord) { r.SessionStoppedUTC = "2026-12-01T11:58:59Z" }},
	} {
		r := tc.row
		tc.mutate(&r)
		if r.Phase != "intent" {
			r.EgressEventSHA256 = r.EventDigest()
		}
		if r.Validate() == nil {
			t.Fatalf("accepted %+v", r)
		}
	}
	settled.SessionStoppedUTC, settled.ElapsedSec, settled.StartBalanceMCU, settled.StopBalanceMCU, settled.SessionCUMilli = settled.SessionStartedUTC, 0, 0, 0, 0
	settled.EgressEventSHA256 = settled.EventDigest()
	must(t, Decode(canonical(t, settled), &ColabEgressRecord{}))
}

func TestLeafReceiptAndModelConstraints(t *testing.T) {
	i := vectorIntent(t)
	a := vectorReceipt(i)
	must(t, Decode(canonical(t, a), &LeafAuditReceipt{}))
	for _, change := range []func(*LeafAuditReceipt){
		func(r *LeafAuditReceipt) { r.SorryBefore = 2 }, func(r *LeafAuditReceipt) { r.AssembledPassed = false },
		func(r *LeafAuditReceipt) { r.IsolatedPassed = false }, func(r *LeafAuditReceipt) { r.Axioms = []string{"sorryAx"} },
		func(r *LeafAuditReceipt) { r.Axioms = []string{"propext", "Classical.choice"} }, func(r *LeafAuditReceipt) { r.Axioms = []string{"propext", "propext"} },
		func(r *LeafAuditReceipt) { r.AssembledFile = "../Challenge.lean" },
	} {
		bad := a
		change(&bad)
		if bad.Validate() == nil {
			t.Fatal("invalid leaf receipt", bad)
		}
	}
	m := vectorAttribution(vectorSettlement(i), 1, a.Binding(vectorComplete(i, canonicalDigest(a)).EventDigest()))
	must(t, m.Validate())
	for _, change := range []func(*OpenProverAttribution){
		func(m *OpenProverAttribution) { m.ModelID += "-other" }, func(m *OpenProverAttribution) { m.ModelRevisionSHA = strings.Repeat("1", 40) },
		func(m *OpenProverAttribution) { m.GPU = "H100" }, func(m *OpenProverAttribution) { m.EffectiveDtype = "uninitialized" },
		func(m *OpenProverAttribution) { m.Calls = 0 }, func(m *OpenProverAttribution) { m.VerifiedLeaves++ },
		func(m *OpenProverAttribution) { m.CumulativeCUMilli++ }, func(m *OpenProverAttribution) { m.CumulativeCU = -1 },
	} {
		bad := m
		change(&bad)
		if bad.Validate() == nil {
			t.Fatal("invalid attribution", bad)
		}
	}
	if validateAttributions([]OpenProverAttribution{m, m}) == nil {
		t.Fatal("duplicate model tuple")
	}
}

func TestBlueprintBindingsAndRevisions(t *testing.T) {
	ref := StatementRef{"leaf", 1, digest([]byte("True"))}
	n := BlueprintNode{NodeID: ref.NodeID, NodeRevision: 1, Depth: 1, LeanStatement: "True", FalsifySpec: SubLemmaCheckSpec{SchemaVersion: SubLemmaCheckSchema, StatementRef: ref, LeanStatement: "True", Kind: "auto"}}
	p := BlueprintPlan{SchemaVersion: BlueprintPlanSchema, Mode: "plan", Branches: []BlueprintBranch{{BranchID: "b01", Nodes: []BlueprintNode{n}}}, AcknowledgedHintIDs: []string{"h1"}, HintPlanBindings: []HintPlanBinding{{HintID: "h1", Action: "pivot_branch", BranchID: "b01"}}, QueryDispositions: []QueryDisposition{{QueryID: "q-008", Disposition: "used_in_plan", CitationKey: "key"}}}
	must(t, Decode(canonical(t, p), &BlueprintPlan{}))
	p.Branches[0].Nodes[0].NodeRevision++
	if p.Validate() == nil {
		t.Fatal("stale check accepted")
	}
	p.Branches[0].Nodes[0] = n
	p.HintPlanBindings[0].HintID = "undelivered"
	if p.Validate() == nil {
		t.Fatal("unacknowledged binding")
	}
	p.HintPlanBindings[0].HintID = "h1"
	p.QueryDispositions = append(p.QueryDispositions, p.QueryDispositions[0])
	if p.Validate() == nil {
		t.Fatal("duplicate query")
	}
}

func TestCriticFindingAndSignedAuthority(t *testing.T) {
	auth := testAuthority(t)
	finding := CriticFinding{Category: "condition_defect", Severity: "major", NodeID: "leaf", Detail: "A strict lower bound is missing."}
	r := CriticReviewRecord{SchemaVersion: CriticReviewSchema, RunID: "run", WaveEpoch: 1, LineageID: "l01", BranchID: "b01", Revision: 0, BlueprintSHA256: digest(nil),
		CriticFamily: "openai", CriticModel: "served", ControllerTabID: "ar-proof-critic", Verdict: "CONDITION_DEFECT", Findings: []CriticFinding{finding}, TimestampUTC: testTime}
	sign := func(r CriticReviewRecord) CriticReviewRecord {
		sig, err := novelty.SignV3(auth.TrustDir, auth.Policy, novelty.V4CriticReview, r)
		must(t, err)
		r.Signature = sig
		return r
	}
	must(t, sign(r).Verify(auth.Policy, []string{"openai"}))
	if sign(r).Verify(auth.Policy, []string{"google"}) == nil {
		t.Fatal("unenrolled critic")
	}
	for _, change := range []func(*CriticReviewRecord){
		func(r *CriticReviewRecord) { r.CriticModel = "missing" }, func(r *CriticReviewRecord) { r.CriticFamily = "google" },
		func(r *CriticReviewRecord) { r.Revision = 2 }, func(r *CriticReviewRecord) { r.LineageID = "l00" },
		func(r *CriticReviewRecord) { r.BranchID = "fast_pass" }, func(r *CriticReviewRecord) { r.Verdict = "unknown" },
		func(r *CriticReviewRecord) { r.Verdict = "INCONCLUSIVE_FALLBACK" }, func(r *CriticReviewRecord) { r.Findings = nil },
		func(r *CriticReviewRecord) { r.Verdict = "REVISE_SKETCH"; r.Findings = nil },
		func(r *CriticReviewRecord) { r.Findings[0].Category = "unknown" }, func(r *CriticReviewRecord) { r.Findings[0].Severity = "unknown" },
		func(r *CriticReviewRecord) { r.Findings[0].Detail = strings.Repeat("x", 2049) },
	} {
		bad := r
		bad.Findings = slices.Clone(r.Findings)
		change(&bad)
		if sign(bad).Verify(auth.Policy, []string{"google", "openai"}) == nil {
			t.Fatal("unauthorized signed review", bad)
		}
	}
	r.Verdict, r.Findings = "INCONCLUSIVE_FALLBACK", []CriticFinding{}
	must(t, sign(r).Verify(auth.Policy, []string{"openai"}))
}

func TestCitationAndSimplifyEvidence(t *testing.T) {
	q := CitationEntry{QueryID: "q-010", BranchID: "b02", Source: "arxiv_api", QuerySHA256: digest(nil), Status: "delivered", Disposition: "used_in_winning_proof", UsedInWinningProof: true, SecretRedactionChecked: true, TimestampUTC: testTime, ResultSHA256: digest(nil)}
	c := CitationsTrace{SchemaVersion: CitationsTraceSchema, MaxQueries: 1, Entries: []CitationEntry{q}}
	must(t, Decode(canonical(t, c), &CitationsTrace{}))
	c.Entries[0].SecretRedactionChecked = false
	if c.Validate() == nil {
		t.Fatal("unredacted delivered result accepted")
	}
	f := SimplifyFindings{SchemaVersion: SimplifyFindingsSchema, Findings: []SimplifyFinding{{FindingID: "f1", Axis: "tactics", File: "Solution/A.lean", Start: 2, End: 4, Recommendation: "remove duplicate steps"}}}
	must(t, f.Validate())
	f.Findings[0].File = "Solution/../Challenge.lean"
	if f.Validate() == nil {
		t.Fatal("unsafe finding path")
	}
	r := SimplifyReceipt{SchemaVersion: SimplifyReceiptSchema, Attempted: true, Outcome: "promoted", Tier2Triggered: true, Tier2Passes: 1, AntiGolfPass: true, LeancheckerPass: true, ComparatorPass: true, SandboxEnforced: true, BaselineAuditSHA256: digest(nil), FinalAuditSHA256: digest(nil)}
	if r.Validate() == nil {
		t.Fatal("promoted without findings")
	}
	r.FindingsApplied = []string{"f1"}
	must(t, r.Validate())
	for _, ids := range [][]string{{""}, {"f1", "f1"}} {
		r.FindingsApplied = ids
		if r.Validate() == nil {
			t.Fatalf("promoted with invalid finding IDs: %q", ids)
		}
	}
}

func TestLegacyEnvelopeSignatureSize(t *testing.T) {
	h := digest(nil)
	a := LegacyRunAttestation{SchemaVersion: LegacyRunAttestationSchema, RunID: "old", LegacyEngineVersion: "0.3.0",
		ChallengeSHA256: h, AuditReceiptSHA256: h, RunMetaSHA256: h, GuardStateSHA256: h, SourceSolutionSHA256: h,
		SourceAuthoritative: true, SourceProverFamily: "openai", SourceContributingFamilies: []string{"openai"}}
	env := LegacyEnvelope{Attestation: a, Signature: make([]byte, ed25519.SignatureSize)}
	must(t, env.Validate())
	for _, size := range []int{0, ed25519.SignatureSize - 1, ed25519.SignatureSize + 1} {
		env.Signature = make([]byte, size)
		if env.Validate() == nil {
			t.Fatalf("accepted %d-byte signature", size)
		}
	}
}

func TestClosedRecords(t *testing.T) {
	p := BlueprintPlan{SchemaVersion: BlueprintPlanSchema, Mode: "plan", QueryDispositions: []QueryDisposition{{QueryID: "q-001", Disposition: "discarded", DiscardReason: "irrelevant"}}}
	raw := canonical(t, p)
	must(t, Decode(raw, &BlueprintPlan{}))
	for _, field := range []string{"hint_plan_bindings", "query_dispositions", "discard_reason"} {
		var fields map[string]any
		must(t, novelty.Decode(raw, &fields))
		if field == "discard_reason" {
			p.QueryDispositions[0].DiscardReason = ""
			fields["query_dispositions"] = p.QueryDispositions
		} else {
			delete(fields, field)
		}
		if Decode(canonical(t, fields), &BlueprintPlan{}) == nil {
			t.Fatal("accepted missing", field)
		}
	}
	s := SubLemmaCheckSpec{SchemaVersion: SubLemmaCheckSchema, StatementRef: StatementRef{"x", 1, digest([]byte("True"))}, LeanStatement: "True", Kind: "auto"}
	must(t, Decode(canonical(t, s), &SubLemmaCheckSpec{}))
	s.LeanStatement = "False"
	if s.Validate() == nil {
		t.Fatal("statement mismatch")
	}
	for _, r := range []interface{ Validate() error }{
		&SimplifyState{SchemaVersion: SimplifyStateSchema, Status: "pending"},
		&SimplifyReceipt{SchemaVersion: SimplifyReceiptSchema, Outcome: "pending"},
		&SimplifyFindings{SchemaVersion: SimplifyFindingsSchema}, &CitationsTrace{SchemaVersion: CitationsTraceSchema, MaxQueries: 2},
	} {
		raw := canonical(t, r)
		must(t, Decode(raw, r))
		if Decode(append([]byte(`{"extra":true,`), raw[1:]...), r) == nil {
			t.Fatal("accepted unknown member")
		}
	}
}
