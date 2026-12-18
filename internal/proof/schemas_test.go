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
