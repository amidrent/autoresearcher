package studio

import (
	"encoding/json"
	"fmt"
	"io/fs"
	"maps"
	"math"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"syscall"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/pipeline"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

const (
	pilotID = "2026-12-bsu-t1-noisy-adr"
	// All three claims in the physical pilot bind this exact declaration.
	pilotTarget     = "Solution.noisy_adr_obstruction_and_chamber_lp"
	exampleTarget   = "Solution.noisy_adr_characterization"
	mainSolution    = "04_proof/Solution/Core/Main.lean"
	exampleSolution = "import Challenge\nnamespace Solution\ntheorem noisy_adr_characterization : Example.square := by\n  ring\nend Solution\n"
)

var noRuntime = regexp.MustCompile(`(?i)\b(?:herdr|ssh|bb|hc-space|cloud-hub|cloud-worker|session_id|worker_template|signature|sandbox_backend)\b|/home/`)

func noLeak(t *testing.T, b []byte) {
	t.Helper()
	if match := noRuntime.Find(b); match != nil {
		t.Fatalf("runtime detail %q", match)
	}
}

func scannerAt(t *testing.T, dir, policy string) *Scanner {
	t.Helper()
	s, err := NewScanner(dir, policy)
	mustOK(t, err)
	t.Cleanup(func() { mustOK(t, s.Close()) })
	return s
}

func scanned(t *testing.T, s *Scanner, id string) *snapshot {
	t.Helper()
	r, err := s.Scan(id)
	mustOK(t, err)
	return r
}

func pilotDir(t *testing.T) string {
	t.Helper()
	dir := os.Getenv("AR_STUDIO_PILOT_RUNS")
	if dir == "" {
		home, err := os.UserHomeDir()
		mustOK(t, err)
		dir = filepath.Join(home, "worktrees", "ar-phase-b-pilot", "runs")
		if _, err := os.Stat(dir); os.IsNotExist(err) {
			t.Skip("external read-only pilot not mounted; set AR_STUDIO_PILOT_RUNS")
		}
	}
	return dir
}

func TestPilotOracle(t *testing.T) {
	s := scannerAt(t, pilotDir(t), "")
	ids, err := s.IDs()
	mustOK(t, err)
	equal(t, len(ids), 5)
	for _, id := range ids {
		r := scanned(t, s, id)
		if !r.IntegrityOK {
			t.Fatalf("%s: %+v", id, r.Issues)
		}
		if r.Files[buildFile] != "" {
			equal(t, r.Stages[5], "complete")
		}
		data, err := json.Marshal(projection([]any{r, r.lean, r.milestones()}))
		mustOK(t, err)
		noLeak(t, data)
	}
	r := scanned(t, s, pilotID)
	for _, status := range r.Stages {
		equal(t, status, "complete")
	}
	equal(t, r.HistoricalComplete, true)
	equal(t, *r.RefereeStatus, RefereeStatus{"APPROVE", "READY_FOR_ARXIV", true})
	equal(t, r.Eligible, false)
	equal(t, r.WavesUsed, 0)
	equal(t, r.GuardWaves, 0)
	equal(t, r.WavesDisplay, 1)
	equal(t, r.score.Sum, 32)
	equal(t, r.falsify.CheckedPoints, 35)
	equal(t, r.Files[pdfFile], "417283ad9f8bc0214f1f27cae0bd7b8ab63a86750787df45e48421cf15b668cb")
	checkPilotGraph(t, r.lean)
}

func checkPilotGraph(t *testing.T, idx LeanIndex) {
	t.Helper()
	equal(t, len(idx.Nodes), 20)
	seen := map[string]bool{}
	edges, solution := 0, 0
	for _, n := range idx.Nodes {
		if n.File == "Solution/Main.lean" {
			solution++
		}
		for _, dep := range n.Deps {
			equal(t, seen[dep], true)
			edges++
		}
		seen[n.ID] = true
		if n.ID == pilotTarget {
			equal(t, n.Start, 169)
			equal(t, n.End, 209)
		}
		if n.Name == "exactIff" {
			equal(t, n.Start, 150)
			equal(t, n.End, 159)
			equal(t, strings.Join(n.Deps, ","), "Challenge.vADR,Challenge.vNoisyOpt,Solution.strictGap,Solution.noiseFloor")
		}
	}
	equal(t, solution, 11)
	equal(t, edges, 54)
	equal(t, len(idx.Claims), 3)
	for i, c := range idx.Claims {
		equal(t, c.LeanDecl, pilotTarget)
		equal(t, seen[c.LeanDecl], true)
		equal(t, [2]int{c.Start, c.End}, [][2]int{{135, 151}, {219, 231}, {435, 449}}[i])
	}
}

type exampleRun struct {
	dir, id, policy string
	signed          *runfixture.Run
}

func (x exampleRun) path(name string) string { return filepath.Join(x.dir, x.id, name) }
func (x exampleRun) write(t *testing.T, name, body string) {
	t.Helper()
	path := x.path(name)
	mustOK(t, os.MkdirAll(filepath.Dir(path), 0700))
	mustOK(t, os.WriteFile(path, []byte(body), 0600))
}
func (x exampleRun) json(t *testing.T, name string, v any) string {
	t.Helper()
	data, err := novelty.Canonical(v)
	mustOK(t, err)
	x.write(t, name, string(data))
	return sha(data)
}
func (x exampleRun) digest(t *testing.T, name string) string {
	t.Helper()
	data, err := os.ReadFile(x.path(name))
	mustOK(t, err)
	return sha(data)
}

func newExample(t *testing.T) exampleRun {
	t.Helper()
	r := runfixture.New(t)
	r.P.TargetDecl = exampleTarget
	r.Rebind(t)
	card, err := admission.Admit(r.Dir, r.K.Config.PolicyPath)
	mustOK(t, err)
	equal(t, card.Admitted(), true)
	x := exampleRun{t.TempDir(), r.P.RunID, r.K.Config.PolicyPath, r}
	mustOK(t, os.CopyFS(x.path(""), os.DirFS(r.Dir)))
	return x
}

func (x exampleRun) proof(t *testing.T) {
	t.Helper()
	x.proofWithSource(t, exampleSolution)
}

func (x exampleRun) proofWithSource(t *testing.T, source string) {
	t.Helper()
	x.write(t, mainSolution, source)
	x.json(t, metaFile, pipeline.RunMeta{Status: "proved", WallMinutes: 12})
	x.json(t, guardFile, pipeline.GuardState{})
	x.json(t, auditFile, verifier.Receipt{Status: "verified", ComparatorPass: true, LeancheckerPass: true, ChallengeSHA256: x.digest(t, admission.ChallengePath),
		ResolvedProofDecl: exampleTarget, SandboxBackend: "herdr", SolutionFiles: []verifier.FileDigest{{Path: "Solution/Core/Main.lean", SHA256: x.digest(t, mainSolution)}}})
}

func (x exampleRun) paper(t *testing.T) {
	t.Helper()
	x.proof(t)
	var claims pipeline.ClaimMap
	var tex strings.Builder
	for i := 1; i <= 3; i++ {
		label := fmt.Sprintf("thm:%d", i)
		fmt.Fprintf(&tex, "\\begin{theorem}[Result %d]\n\\label{%s}\n\\end{theorem}\n", i, label)
		claims.Claims = append(claims.Claims, pipeline.Claim{PaperClaimID: label, TeXLabel: label, LeanDecl: exampleTarget, AuditReceiptSHA256: x.digest(t, auditFile)})
	}
	x.write(t, pdfFile, "%PDF-1.7\nraw /ho"+"me/private/bytes \x00\xff\n%%EOF")
	x.write(t, texFile, tex.String()+"% herdr /ho"+"me/private/location\n")
	x.json(t, claimsFile, claims)
	x.write(t, tablesFile, `{"tables":[],"scalars":[]}`)
	x.write(t, explorerFile, "fixture")
	x.json(t, buildFile, pipeline.BuildMeta{
		SchemaVersion: "ar.paper_build.v1", PaperPDFSHA256: x.digest(t, pdfFile),
		PaperTeXSHA256: x.digest(t, texFile), ExplorerHTMLSHA256: x.digest(t, explorerFile),
	})
	x.write(t, formalReport, "Formal, session `private-locator`\nAPPROVE\n")
	x.write(t, refereeReport, "Reviewed by HC-SPACE on cloud-hub /ho"+"me/other/host\n")
	x.write(t, defenseFile, strings.Repeat("Доказательство. ", 20)+" ssh bb cloud-worker")
	x.bindReviews(t)
}

func (x exampleRun) bindReviews(t *testing.T) {
	t.Helper()
	b := pipeline.Bindings{PaperPDFSHA256: x.digest(t, pdfFile), PaperTeXSHA256: x.digest(t, texFile), ClaimMapSHA256: x.digest(t, claimsFile), AuditReceiptSHA256: x.digest(t, auditFile)}
	for receipt, report := range map[string]string{formalFile: formalReport, refereeFile: refereeReport} {
		x.json(t, receipt, pipeline.Review{Bindings: b, ReportSHA256: x.digest(t, report), SessionID: "private-locator"})
	}
}

const (
	proofDir       = "04_proof/"
	projectionTime = "2026-12-01T12:00:00Z"
)

func warningFixture(t *testing.T, node string, revision int) proof.FalsifyWarning {
	t.Helper()
	w := proof.FalsifyWarning{
		SchemaVersion: proof.FalsifyWarningSchema, BranchID: "b01", TimestampUTC: projectionTime,
		StatementRef: proof.StatementRef{NodeID: node, NodeRevision: revision, LeanStatementSHA256: sha([]byte(node))},
		IRSHA256:     sha(nil), SolverBackend: "numeric", EvidenceKind: "numerical_violation", PointScale: 1,
		DefectClass: "direction_inverted", NormalizedMargin: 0.125, Detail: "numerical evidence only; not a kernel refutation",
		CandidatePoint: map[string]string{"x": "hidden-coordinate"},
	}
	w.WarningID = "warn-" + sha(fmt.Appendf(nil, "%s:%s:%d:%s:%s", w.BranchID, w.NodeID, revision, w.LeanStatementSHA256, w.DefectClass))
	mustOK(t, w.Validate())
	return w
}

func warningLines(t *testing.T, warnings ...proof.FalsifyWarning) string {
	t.Helper()
	var out strings.Builder
	for _, w := range warnings {
		line, err := novelty.Canonical(w)
		mustOK(t, err)
		mustOK(t, proof.Decode(line, &proof.FalsifyWarning{}))
		out.Write(line)
		out.WriteByte('\n')
	}
	return out.String()
}

func (x exampleRun) graph(t *testing.T, nodes ...proof.ProofNode) {
	t.Helper()
	x.json(t, proofDir+proofGraph, proof.ProofGraph{SchemaVersion: proof.ProofGraphSchema, GraphVersion: 2,
		Phase: "blueprint_portfolio", CheckpointEvent: "plan", Nodes: nodes})
}

func (x exampleRun) critic(t *testing.T, file string, review proof.CriticReviewRecord) {
	t.Helper()
	review.RunID, review.SchemaVersion = x.id, proof.CriticReviewSchema
	review.CriticFamily, review.CriticModel, review.ControllerTabID = "google", "internal-model", "hidden-control-tab"
	review.LineageID, review.BlueprintSHA256, review.TimestampUTC = "l01", sha(nil), projectionTime
	review.Signature = []byte("private-review-signature")
	if review.Verdict == "REVISE_SKETCH" {
		review.Findings = []proof.CriticFinding{{Category: "logic_gap", Severity: "major", NodeID: "b01:n", Detail: "private-finding at /tmp/private-proof"}}
	}
	mustOK(t, review.Validate())
	x.json(t, proofDir+criticDir+"/"+file, review)
}

func attributionFixture(t *testing.T, tier string, milli int64, calls int) proof.OpenProverAttribution {
	t.Helper()
	matrix, err := proof.LoadColabRuntimeMatrix()
	mustOK(t, err)
	hardware := matrix.Tiers[tier]
	model := matrix.Models[hardware.ModelKey]
	binding := proof.VerifiedLeafBinding{CallID: "privatecall" + strings.TrimPrefix(tier, "tier_"), BranchID: "b01", NodeID: "b01:n", NodeRevision: 1, Round: 2,
		LeafDecl: exampleTarget, GoalSHA256: sha(nil), CandidateSHA256: sha([]byte("candidate")), AssembledFile: "Solution/Main.lean",
		AssembledFileSHA256: sha(nil), LocalAuditReceiptSHA256: sha([]byte(tier)), EgressEventSHA256: sha([]byte("event-" + tier)),
		ModelRepo: model.HFRepo, ModelRevisionSHA: model.HFRevisionSHA}
	m := proof.OpenProverAttribution{ModelID: model.HFRepo, ModelRevisionSHA: model.HFRevisionSHA, GPU: hardware.GPUCascadeOrder[0],
		EffectiveDtype: "fp8_per_tensor", Calls: calls, VerifiedLeaves: 1, CumulativeCUMilli: milli,
		CumulativeCU: float64(milli) / 1000, VerifiedLeafBindings: []proof.VerifiedLeafBinding{binding}}
	mustOK(t, m.Validate())
	return m
}

func (x exampleRun) provenance(t *testing.T, models ...proof.OpenProverAttribution) {
	t.Helper()
	p := proof.ProofProvenance{SchemaVersion: proof.ProofProvenanceSchema, RunID: x.id, Stage4Mode: "blueprint_portfolio", OpenProverModels: models}
	x.json(t, proofDir+provenanceFile, proof.ProofEnvelope{Provenance: p, Signature: []byte("private-proof-signature")})
}

func TestLegacyRunOmitsProofProjections(t *testing.T) {
	x := newExample(t)
	x.paper(t)
	s := scannerAt(t, x.dir, "")
	check := func() {
		t.Helper()
		r := scanned(t, s, x.id)
		equal(t, r.HistoricalComplete, true)
		equal(t, len(r.OptionalProjectionWarnings), 0)
		detail := projection(r).(map[string]any)
		for _, key := range []string{"falsify_warnings", "critic_reviews", "open_prover_summary", "optional_projection_warnings"} {
			if _, ok := detail[key]; ok {
				t.Fatalf("unexpected legacy field %s", key)
			}
		}
	}
	check()
	x.json(t, proofDir+provenanceFile, proof.ProofEnvelope{Provenance: proof.ProofProvenance{SchemaVersion: proof.ProofProvenanceSchemaV1, RunID: x.id}})
	x.write(t, proofDir+"colab_egress.jsonl", `{"session_cu_milli":999999}`)
	check()
}

func TestFalsifyWarningsUseOnlyCurrentGraphRevision(t *testing.T) {
	x := newExample(t)
	x.proof(t)
	x.provenance(t)
	w := warningFixture(t, "b01:n", 2)
	node := proof.ProofNode{LeanNode: proof.LeanNode{ID: w.NodeID, Name: "n"}, NodeRevision: 2,
		LeanStatementSHA256: w.LeanStatementSHA256, LeanDeclID: exampleTarget}
	older := node
	older.NodeRevision = 1
	x.graph(t, node, older,
		proof.ProofNode{LeanNode: proof.LeanNode{ID: "b01:fallback", Name: "fallback"}, NodeRevision: 1},
		proof.ProofNode{LeanNode: proof.LeanNode{ID: "b01:old", Name: "old"}, NodeRevision: 1, Status: "superseded"},
		proof.ProofNode{LeanNode: proof.LeanNode{ID: "b01:drift", Name: "drift"}, NodeRevision: 1, LeanStatementSHA256: sha(nil)})
	log := warningLines(t, w, warningFixture(t, w.NodeID, 1), warningFixture(t, "b01:missing", 3),
		warningFixture(t, "b01:fallback", 1), warningFixture(t, "b01:old", 1), warningFixture(t, "b01:drift", 1))
	x.write(t, proofDir+warningLog, log)
	s := scannerAt(t, x.dir, "")
	r := scanned(t, s, x.id)
	equal(t, len(r.OptionalProjectionWarnings), 0)
	equal(t, len(r.FalsifyWarnings), 6)
	equal(t, r.FalsifyWarnings[0], FalsifyWarningProjection{w.WarningID, w.BranchID, w.NodeID, 2, w.LeanStatementSHA256,
		"direction_inverted", 0.125, w.Detail, exampleTarget})
	for i, want := range []string{exampleTarget, "", "", "fallback", "", ""} {
		equal(t, r.FalsifyWarnings[i].MappedDecl, want)
	}
	x.graph(t, older, node, node) // a tie is ambiguous, even with a familiar declaration
	r = scanned(t, s, x.id)
	equal(t, r.FalsifyWarnings[0].MappedDecl, "")
	equal(t, len(r.OptionalProjectionWarnings), 1)
	x.graph(t, node)
	x.write(t, proofDir+warningLog, strings.Repeat(log, 84))
	r = scanned(t, s, x.id)
	equal(t, len(r.FalsifyWarnings), 500)
	equal(t, len(r.OptionalProjectionWarnings), 1)
}

func TestUnplannedHelperWarningIDs(t *testing.T) {
	const prefix = "b01:Solution/Main.lean#"
	limit := prefix + strings.Repeat("x", 256-len(prefix))
	for _, id := range []string{prefix + "Solution.aux_bound", "b01:Solution/Core/Bounds.lean#Solution.α₂'", limit} {
		var p proofProjection
		w := warningFixture(t, id, 1)
		p.warnings([]byte(warningLines(t, w)), nil)
		equal(t, len(p.OptionalProjectionWarnings), 0)
		equal(t, len(p.FalsifyWarnings), 1)
		equal(t, p.FalsifyWarnings[0].NodeID, id)
		equal(t, p.FalsifyWarnings[0].MappedDecl, "")
	}
	for _, id := range []string{
		"b01:Solution/../etc/passwd#x", "b01:Solution/../Main.lean#x", "b01:/var/private/Main.lean#x",
		"b01:Solution//Main.lean#x", "b01:Solution/./Main.lean#x", `b01:Solution/Core\Main.lean#x`,
		"b01:Solution/var/private/Main.lean#x", "b01:Solution/Main.txt#x", "b02:Solution/Main.lean#x",
		prefix, prefix + "x#y", prefix + "x\ny", prefix + "../x", prefix + "controller_tab_id", limit + "x",
	} {
		t.Run(id, func(t *testing.T) {
			var p proofProjection
			p.warnings([]byte(warningLines(t, warningFixture(t, id, 1))), nil)
			equal(t, len(p.FalsifyWarnings), 0)
			equal(t, strings.Join(p.OptionalProjectionWarnings, ","), "Malformed falsifier warning.")
		})
	}
}

func TestCriticOrderAndCumulativeProverAttribution(t *testing.T) {
	x := newExample(t)
	x.proof(t)
	x.graph(t, proof.ProofNode{LeanNode: proof.LeanNode{ID: "target"}, NodeRevision: 1})
	x.write(t, proofDir+warningLog, "")
	x.critic(t, "a.json", proof.CriticReviewRecord{WaveEpoch: 2, BranchID: "b01", Verdict: "PASS"})
	x.critic(t, "b.json", proof.CriticReviewRecord{WaveEpoch: 1, BranchID: "b02", Verdict: "PASS"})
	x.critic(t, "c.json", proof.CriticReviewRecord{WaveEpoch: 1, BranchID: "b01", Revision: 1, Verdict: "PASS"})
	x.critic(t, "d.json", proof.CriticReviewRecord{WaveEpoch: 1, BranchID: "b01", Verdict: "REVISE_SKETCH"})
	x.write(t, proofDir+criticDir+"/pending.tmp", "not a review")
	first := attributionFixture(t, "tier_32b", 100, 3)
	x.provenance(t, first)
	s := scannerAt(t, x.dir, "")
	equal(t, scanned(t, s, x.id).OpenProverSummary.ColabCalls, 3)
	// Restart with a second model and repairs. Never replay prior spending or
	// derive credit from an individual attempt, settlement or leaf binding.
	second := attributionFixture(t, "tier_8b", 200, 5)
	x.provenance(t, first, second)
	x.write(t, proofDir+"colab_egress.jsonl", strings.Repeat(`{"session_cu_milli":999999}`+"\n", 5))
	for _, reader := range []*Scanner{s, scannerAt(t, x.dir, "")} {
		r := scanned(t, reader, x.id)
		equal(t, len(r.OptionalProjectionWarnings), 0)
		equal(t, len(r.CriticReviews), 4)
		for i, key := range []string{"1:b01:0", "1:b01:1", "1:b02:0", "2:b01:0"} {
			c := r.CriticReviews[i]
			equal(t, fmt.Sprintf("%d:%s:%d", c.WaveEpoch, c.BranchID, c.Revision), key)
		}
		equal(t, r.CriticReviews[0], CriticReviewProjection{1, "b01", 0, "REVISE_SKETCH", "google", 1, "logic gap"})
		got := r.OpenProverSummary
		equal(t, len(got.Models), 2)
		equal(t, got.Models[1], OpenProverModelProjection{second.ModelID, second.ModelRevisionSHA, second.GPU, second.EffectiveDtype, 5, 1, 0.2})
		equal(t, got.TotalColabCU, 0.3)
		equal(t, got.ColabCalls, 8)
		equal(t, got.ColabVerifiedLeaves, 2)
	}
}

func TestOptionalProjectionFailuresPreserveEvidence(t *testing.T) {
	x := newExample(t)
	s := scannerAt(t, x.dir, x.policy)
	before := scanned(t, s, x.id)
	check := func() *snapshot {
		t.Helper()
		r := scanned(t, s, x.id)
		if len(r.OptionalProjectionWarnings) == 0 {
			t.Fatal("optional failure was silent")
		}
		equal(t, r.Stages, before.Stages)
		equal(t, r.IntegrityOK, true)
		equal(t, r.HistoricalComplete, before.HistoricalComplete)
		equal(t, r.Eligible, before.Eligible)
		equal(t, r.size, before.size)
		equal(t, maps.Equal(r.Files, before.Files), true)
		equal(t, maps.Equal(r.Fingerprints, before.Fingerprints), true)
		if before.RefereeStatus != nil {
			equal(t, *r.RefereeStatus, *before.RefereeStatus)
		}
		return r
	}
	x.provenance(t) // v2, missing log and graph; not evidence of progress
	check()
	x.paper(t)
	x.setReview(t, formalFile, "APPROVE", "Verdict: APPROVE")
	x.setReview(t, refereeFile, "READY_FOR_ARXIV", "Verdict: READY_FOR_ARXIV")
	before = scanned(t, s, x.id)
	equal(t, before.RefereeStatus.Approved, true)
	good := warningLines(t, warningFixture(t, "b01:n", 1))
	x.write(t, proofDir+warningLog, "{bad\n"+good+"null\n")
	x.write(t, proofDir+proofGraph, "[]")
	x.write(t, proofDir+provenanceFile, `{"open_prover_models":[]}`)
	x.write(t, proofDir+criticDir+"/bad.json", "{")
	r := check()
	equal(t, len(r.OptionalProjectionWarnings), 4)
	equal(t, len(r.FalsifyWarnings), 1)
	equal(t, r.FalsifyWarnings[0].MappedDecl, "")
	equal(t, r.OpenProverSummary, nil)
	equal(t, len(r.CriticReviews), 0)
	mustOK(t, os.Remove(x.path(proofDir+criticDir+"/bad.json")))
	x.provenance(t)
	x.write(t, proofDir+proofGraph, `{"schema_version":"ar.proof_graph.v1","nodes":[]}`)
	x.write(t, proofDir+warningLog, strings.Repeat("x", (4<<20)+1))
	equal(t, len(check().FalsifyWarnings), 0)
	// Both files fit alone, but the graph (including whitespace) and log
	// together do not. An independent 4 MiB limit per file would fail here.
	x.write(t, proofDir+proofGraph, `{"schema_version":"ar.proof_graph.v1","nodes":[]}`+strings.Repeat(" ", 3<<20))
	x.write(t, proofDir+warningLog, good+strings.Repeat(" ", 2<<20))
	equal(t, len(check().FalsifyWarnings), 0)
}

func TestOptionalProjectionRejectsAliasesAndSpecialFiles(t *testing.T) {
	x := newExample(t)
	x.proof(t)
	s := scannerAt(t, x.dir, "")
	other := exampleRun{dir: t.TempDir(), id: x.id}
	other.write(t, proofDir+warningLog, warningLines(t, warningFixture(t, "b01:n", 1)))
	other.critic(t, "elsewhere.json", proof.CriticReviewRecord{WaveEpoch: 1, BranchID: "b01", Verdict: "PASS"})
	other.provenance(t, attributionFixture(t, "tier_32b", 100, 3))
	for _, file := range []string{warningLog, criticDir} {
		mustOK(t, os.Symlink(other.path(proofDir+file), x.path(proofDir+file)))
	}
	mustOK(t, os.Link(other.path(proofDir+provenanceFile), x.path(proofDir+provenanceFile)))
	mustOK(t, syscall.Mkfifo(x.path(proofDir+proofGraph), 0600))
	check := func() {
		r := scanned(t, s, x.id)
		equal(t, r.HistoricalComplete, true)
		equal(t, len(r.OptionalProjectionWarnings), 4)
		equal(t, len(r.CriticReviews)+len(r.FalsifyWarnings), 0)
		equal(t, r.OpenProverSummary, nil)
	}
	check()
	mustOK(t, os.Remove(x.path(proofDir+criticDir)))
	mustOK(t, os.Mkdir(x.path(proofDir+criticDir), 0700))
	mustOK(t, os.Symlink(other.path(proofDir+criticDir+"/elsewhere.json"), x.path(proofDir+criticDir+"/alias.json")))
	check()
}

func TestOpenProverRejectsInvalidTotals(t *testing.T) {
	m := attributionFixture(t, "tier_8b", 100, 3)
	for _, field := range []string{"cu", "calls", "leaves", "gpu"} {
		other := m
		switch field {
		case "cu":
			other.CumulativeCUMilli = math.MaxInt64
			other.CumulativeCU = float64(other.CumulativeCUMilli) / 1000
		case "calls":
			other.Calls = math.MaxInt
		case "leaves":
			other.VerifiedLeaves = -1
		case "gpu":
			other.GPU = "/tmp/private-proof"
		}
		equal(t, summarizeModels([]proof.OpenProverAttribution{m, other}), nil)
	}
}

func TestScannerPaperBuildBindings(t *testing.T) {
	for _, tc := range []struct{ schema, html, htmlField string }{
		{"ar.paper_build.v1", explorerFile, "explorer_html_sha256"},
		{paper.BuildMetaV2Schema, draftHTMLFile, "explorer_draft_sha256"},
	} {
		t.Run(tc.schema, func(t *testing.T) {
			x := newExample(t)
			if tc.schema == paper.BuildMetaV2Schema {
				completePaperFixture(t, x)
				x.write(t, explorerFile, "separate Stage 7 explorer")
			} else {
				x.paper(t)
			}
			s := scannerAt(t, x.dir, x.policy)
			clean := scanned(t, s, x.id)
			equal(t, clean.Stages[5], "complete")
			equal(t, clean.IntegrityOK, true)
			invalid := func(name string) {
				t.Helper()
				r := scanned(t, s, x.id)
				equal(t, r.Stages[5], "invalid")
				equal(t, r.bad[name], true)
			}
			for _, name := range []string{pdfFile, texFile, tc.html} {
				original := string(clean.raw[name])
				x.write(t, name, original+" ")
				invalid(name)
				x.write(t, name, original)
			}

			var meta map[string]any
			mustOK(t, json.Unmarshal(clean.raw[buildFile], &meta))
			equal[any](t, meta["schema_version"], tc.schema)
			meta["unexpected"] = true
			x.json(t, buildFile, meta)
			invalid(buildFile)
			delete(meta, "unexpected")
			meta["schema_version"] = "ar.paper_build.v99"
			x.json(t, buildFile, meta)
			invalid(buildFile)

			savedHTML := string(clean.raw[tc.html])
			savedHash := meta[tc.htmlField]
			meta["schema_version"], meta[tc.htmlField] = tc.schema, ""
			mustOK(t, os.Remove(x.path(tc.html)))
			x.json(t, buildFile, meta)
			invalid(buildFile)

			// Restore the bound HTML so the PDF header check is tested in isolation.
			x.write(t, tc.html, savedHTML)
			meta[tc.htmlField] = savedHash
			// A matching digest alone cannot turn arbitrary bytes into a PDF.
			x.write(t, pdfFile, "not a PDF")
			meta["paper_pdf_sha256"] = x.digest(t, pdfFile)
			x.json(t, buildFile, meta)
			invalid(pdfFile)
		})
	}
}

func TestSignedSweepTTLAndTerminalEvidence(t *testing.T) {
	x := newExample(t)
	s := scannerAt(t, x.dir, x.policy)
	bundle := x.signed.B
	when, err := time.Parse(time.RFC3339, bundle.Sweep.CheckedAt)
	mustOK(t, err)
	bundle.Sweep.TTLHours = 1
	x.signed.K.Sign(&bundle)
	x.json(t, admission.ClearancePath, bundle)
	s.now = func() time.Time { return when.Add(59 * time.Minute) }
	r := scanned(t, s, x.id)
	equal(t, r.Stages, [7]string{"complete", "complete", "complete", "missing", "missing", "missing", "missing"})
	var checked novelty.ClearanceBundle
	mustOK(t, novelty.Decode(r.raw[admission.ClearancePath], &checked))
	mustOK(t, novelty.VerifyClearance(checked, x.signed.K.P, r.problem.ProverFamily, s.now()))
	equal(t, r.Eligible, true)
	s.now = func() time.Time { return when.Add(time.Hour) }
	equal(t, scanned(t, s, x.id).Eligible, false)
	s.now = func() time.Time { return when.Add(5 * time.Minute) }
	bundle.Sweep.TTLHours = 2
	x.json(t, admission.ClearancePath, bundle)
	equal(t, scanned(t, s, x.id).Eligible, false) // stale signature
	bundle.Sweep.TTLHours = 25
	x.signed.K.Sign(&bundle)
	x.json(t, admission.ClearancePath, bundle)
	equal(t, scanned(t, s, x.id).Eligible, false)
	x.json(t, admission.ClearancePath, x.signed.B)
	x.write(t, waveFile, `{"waves_completed":0}`)
	equal(t, scanned(t, s, x.id).Eligible, false)
	x.paper(t)
	s.now = func() time.Time { return when.Add(48 * time.Hour) }
	r = scanned(t, s, x.id)
	equal(t, r.HistoricalComplete, true)
	equal(t, r.Eligible, false)
	equal(t, len(r.Claims), 3)
	for _, c := range r.Claims {
		equal(t, c.LeanDecl, exampleTarget)
	}
}

func TestScannerPartialInvalidAndBarrier(t *testing.T) {
	x := newExample(t)
	s := scannerAt(t, x.dir, x.policy)
	x.write(t, admission.ScorecardPath, `{"verdict":"HOLD"}`)
	x.write(t, barrierFile, "The obstruction remains.")
	x.write(t, pdfFile, "%PDF-1.7")
	x.write(t, defenseFile, "short")
	r := scanned(t, s, x.id)
	equal(t, r.Stages, [7]string{"complete", "complete", "partial", "barrier", "missing", "partial", "partial"})
	_, _, err := r.document("paper.pdf")
	wantErr(t, err, errConflict)
	_, _, err = r.document("../paper.pdf")
	wantErr(t, err, fs.ErrNotExist)
	x.write(t, admission.ProblemPath, `{"run_id":0}`)
	x.write(t, admission.ScriptPath, "changed")
	x.write(t, auditFile, `{"status":"rejected"}`)
	r = scanned(t, s, x.id)
	equal(t, r.Stages[0], "invalid")
	equal(t, r.Stages[1], "invalid")
	equal(t, r.Stages[2], "invalid")
	equal(t, r.Stages[4], "partial")
	equal(t, r.IntegrityOK, false)
	equal(t, r.HistoricalComplete, false)
}

func TestScannerRejectsAliasesAndSpecialFiles(t *testing.T) {
	x := newExample(t)
	s := scannerAt(t, x.dir, x.policy)
	for _, id := range []string{"..", "a", "/ab", "ab/cc", "foo\\bar"} {
		_, err := s.Scan(id)
		wantErr(t, err, ErrInvalidRecord)
	}
	link := filepath.Join(t.TempDir(), "runs")
	mustOK(t, os.Symlink(x.dir, link))
	_, err := NewScanner(link, "")
	wantErr(t, err, errArtifact)
	mustOK(t, os.Symlink(x.id, filepath.Join(x.dir, "alias")))
	_, err = s.Scan("alias")
	wantErr(t, err, errArtifact)
	mustOK(t, os.MkdirAll(x.path("04_proof"), 0700))
	mustOK(t, os.Symlink("../01_intake", x.path(solutionDir)))
	mustOK(t, os.Link(x.path(admission.ScriptPath), x.path(barrierFile)))
	mustOK(t, os.MkdirAll(x.path("06_paper"), 0700))
	mustOK(t, syscall.Mkfifo(x.path(pdfFile), 0600))
	mustOK(t, os.Symlink("../01_intake/Challenge.lean", x.path(texFile)))
	r := scanned(t, s, x.id)
	for _, name := range []string{solutionDir, admission.ScriptPath, barrierFile, pdfFile, texFile} {
		equal(t, r.bad[name], true)
	}
	_, err = readArtifact(s.root, "../bad", 32)
	wantErr(t, err, errArtifact)
	_, err = readArtifact(s.root, x.id+"/"+admission.ChallengePath, 1)
	wantErr(t, err, errArtifact)
}

func TestPartialProofAndAbsentSorryCount(t *testing.T) {
	x := newExample(t)
	s := scannerAt(t, x.dir, x.policy)
	mustOK(t, os.MkdirAll(x.path(solutionDir), 0700))
	equal(t, scanned(t, s, x.id).Stages[3], "missing")
	x.write(t, "04_proof/notes/progress.md", "Work in progress")
	equal(t, scanned(t, s, x.id).Stages[3], "partial")
	x.proof(t)
	r := scanned(t, s, x.id)
	equal(t, r.Stages[4], "complete")
	var receipt map[string]any
	mustOK(t, json.Unmarshal(r.raw[auditFile], &receipt))
	delete(receipt, "sorry_count")
	x.json(t, auditFile, receipt)
	r = scanned(t, s, x.id)
	equal(t, r.Stages[4], "partial")
	equal(t, r.HistoricalComplete, false)
}

func TestScannerRotationIdentity(t *testing.T) {
	x := newExample(t)
	prior, err := os.Stat(x.path(admission.ChallengePath))
	mustOK(t, err)
	other, err := os.Open(x.path(admission.ProblemPath))
	mustOK(t, err)
	defer other.Close()
	wantErr(t, checkOpened(other, prior, 32<<20), errRotation)
	mustOK(t, os.Remove(x.path(admission.ProblemPath)))
	wantErr(t, checkOpened(other, prior, 32<<20), errRotation)
}

func TestLeanScopesAndClaimFailures(t *testing.T) {
	source := `namespace Challenge
/- def phantom := 42 /- nested -/ -/
def irrelevant := "quoted \"phantom\""
namespace Core
def a := 2 -- irrelevant
end Core
open Core
theorem b : a = Core.a := by
  rfl
-- irrelevant
end Challenge`
	nodes, err := indexLean(map[string]string{"Challenge.lean": source})
	mustOK(t, err)
	equal(t, len(nodes), 3)
	equal(t, nodes[2].Start, 8)
	equal(t, nodes[2].End, 9)
	equal(t, slices.Equal(nodes[2].Deps, []string{"Challenge.Core.a"}), true)
	for _, bad := range []string{"/- unfinished", "import Challenge", "import Solution.NotHere", "def a := 1\ndef a := 2"} {
		_, err = indexLean(map[string]string{"Challenge.lean": bad})
		wantErr(t, err, errLean)
	}
	idx := LeanIndex{Nodes: nodes}
	claims := []pipeline.Claim{{TeXLabel: "t", LeanDecl: nodes[2].ID, AuditReceiptSHA256: "ok"}}
	for _, tex := range []string{`% \label{t}`, `\label{t}`, `\begin{lemma}\label{t}`, `\label{t}\label{t}`} {
		wantErr(t, idx.matchClaims(claims, tex, "ok"), ErrInvalidRecord)
	}
}

func TestLeanHasSorryIsLexicalAndLocal(t *testing.T) {
	source := `namespace Proof
	/- sorry /- admit -/ -/
def quoted := "admit \" sorry" -- sorry
lemma clean : True := by
  /- sorry
     /- " -/ admit -/
  trivial -- admit
lemma hole : True := by
  sorry
lemma next : True := by trivial
example : True := by sorry
lemma admitted : True := by /- -/ admit
def names := (sorryAx, sorry', sorry₂, admitted, never_sorry, Foo.admit, myadmit, «sorry», admit?, sorry!)
end Proof`
	nodes, err := indexLean(map[string]string{"Solution/Main.lean": source})
	mustOK(t, err)
	want := map[string]bool{"quoted": false, "clean": false, "hole": true, "next": false, "admitted": true, "names": false}
	equal(t, len(nodes), len(want))
	for _, node := range nodes {
		expected, ok := want[node.Name]
		if !ok || node.HasSorry != expected {
			t.Fatalf("unexpected sorry status for %+v", node)
		}
	}
}

func (x exampleRun) setReview(t *testing.T, file, verdict, text string) {
	t.Helper()
	data, err := os.ReadFile(x.path(file))
	mustOK(t, err)
	var review pipeline.Review
	mustOK(t, json.Unmarshal(data, &review))
	report := map[string]string{formalFile: formalReport, refereeFile: refereeReport}[file]
	x.write(t, report, text)
	review.Verdict, review.ReportSHA256 = verdict, x.digest(t, report)
	x.json(t, file, review)
}

func TestRefereeStatusSeparatesVerdictsFromArtifactReadiness(t *testing.T) {
	x := newExample(t)
	s := scannerAt(t, x.dir, "")
	equal(t, scanned(t, s, x.id).RefereeStatus, nil)
	x.paper(t)
	for _, want := range []RefereeStatus{
		{}, {"APPROVE", "", false}, {"APPROVE", "REQUEST_CHANGES", false},
		{"REJECT", "APPROVE", false}, {"REJECT", "READY_FOR_ARXIV", false}, {"APPROVE", "APPROVE", false},
		{"APPROVE", "NEEDS_MAJOR_REVISION", false}, {"APPROVE", "NEEDS_MINOR_REVISION", false},
		{"APPROVE", "READY_FOR_ARXIV", true}, {"APPROVE", "APPROVED_FOR_ARCHIVE", true},
	} {
		x.setReview(t, formalFile, want.FormalistVerdict, "Verdict: "+want.FormalistVerdict)
		x.setReview(t, refereeFile, want.RefereeVerdict, "Verdict: "+want.RefereeVerdict)
		r := scanned(t, s, x.id)
		equal(t, *r.RefereeStatus, want)
		equal(t, r.Stages[6], "complete")
		equal(t, r.HistoricalComplete, true)
	}
	x.write(t, defenseFile, "Too short.")
	equal(t, scanned(t, s, x.id).RefereeStatus.Approved, false)
	x.write(t, defenseFile, strings.Repeat("a", 200))
	equal(t, scanned(t, s, x.id).RefereeStatus.Approved, true)
	x.write(t, refereeReport, "Edited after approval.")
	r := scanned(t, s, x.id)
	equal(t, r.Stages[6], "invalid")
	equal(t, r.RefereeStatus.Approved, false)
	equal(t, r.HistoricalComplete, false)
}

func TestRefereeStatusRequiresSingleMatchingVerdictInEachBoundReport(t *testing.T) {
	x := newExample(t)
	x.paper(t)
	s := scannerAt(t, x.dir, "")
	const formal = "Final Verdict: **APPROVE**.\r\n"
	const siam = "# Review\n\tEditorial verdict : READY_FOR_ARXIV.\n"
	for _, tc := range []struct {
		formal, siam string
		approved     bool
	}{
		{formal, siam, true},
		{"APPROVE", siam, false}, {formal, "READY_FOR_ARXIV", false},
		{"Verdict: REJECT", siam, false}, {formal, "Verdict: APPROVED_FOR_ARCHIVE", false},
		{formal + "Verdict: APPROVE", siam, false}, {formal, siam + "Verdict:", false},
		{formal, siam + "FINAL VERDICT: UNKNOWN", false}, {formal, "Verdict: ready_for_arxiv", false},
	} {
		x.setReview(t, formalFile, "APPROVE", tc.formal)
		x.setReview(t, refereeFile, "READY_FOR_ARXIV", tc.siam)
		r := scanned(t, s, x.id)
		equal(t, r.Stages[6], "complete")
		equal(t, r.RefereeStatus.Approved, tc.approved)
	}
}

func TestRefereeStatusInRunListAndDetail(t *testing.T) {
	a := testAPI(t, true)
	a.x.paper(t)
	a.x.setReview(t, formalFile, "APPROVE", "Verdict: APPROVE")
	for _, verdict := range []string{"READY_FOR_ARXIV", "APPROVED_FOR_ARCHIVE", "APPROVE", "REQUEST_CHANGES", "READY_FOR_ARXIV, session `private`"} {
		a.x.setReview(t, refereeFile, verdict, "Verdict: "+verdict)
		list := a.call(a.advisor, "GET /api/runs", "", 200)
		noLeak(t, list.Body.Bytes())
		runs := decodeResponse[struct{ Runs []RunSummary }](t, list).Runs
		detail := a.call(a.owner, "GET {run}", "", 200)
		summary := decodeResponse[RunSummary](t, detail)
		equal(t, *runs[0].RefereeStatus, *summary.RefereeStatus)
		equal(t, summary.RefereeStatus.FormalistVerdict, "APPROVE")
		equal(t, summary.RefereeStatus.Approved, verdict == "READY_FOR_ARXIV" || verdict == "APPROVED_FOR_ARCHIVE")
		if strings.Contains(verdict, "private") {
			equal(t, summary.RefereeStatus.RefereeVerdict, "")
		} else {
			equal(t, summary.RefereeStatus.RefereeVerdict, verdict)
		}
	}
}

func TestEveryFingerprintInputMatters(t *testing.T) {
	x := newExample(t)
	x.paper(t)
	s := scannerAt(t, x.dir, x.policy)
	r := scanned(t, s, x.id)
	f := r.Files
	equal(t, r.Fingerprints[6], sha([]byte("s6:"+f[pdfFile]+":"+f[texFile]+":"+f[claimsFile])))
	want := "s7:" + strings.Join([]string{f[formalReport], f[refereeReport], f[defenseFile], f[pdfFile], f[texFile], f[claimsFile], f[auditFile]}, ":")
	equal(t, r.Fingerprints[7], sha([]byte(want)))
	for _, name := range []string{formalReport, refereeReport, defenseFile, pdfFile, texFile, claimsFile, auditFile} {
		before := r.raw[name]
		x.write(t, name, string(before)+" ")
		next := scanned(t, s, x.id)
		if next.Fingerprints[7] == r.Fingerprints[7] {
			t.Fatal(name)
		}
		x.write(t, name, string(before))
	}
}

func TestReceiptAndClaimBindings(t *testing.T) {
	x := newExample(t)
	x.paper(t)
	s := scannerAt(t, x.dir, x.policy)
	x.write(t, "04_proof/Solution/Extra.lean", "def hidden := 42")
	x.json(t, claimsFile, pipeline.ClaimMap{Claims: []pipeline.Claim{{AuditReceiptSHA256: "old"}}})
	r := scanned(t, s, x.id)
	for _, stage := range []int{5, 6, 7} {
		equal(t, r.Stages[stage-1], "invalid")
	}
	_, _, err := r.document("Solution/Extra.lean")
	wantErr(t, err, errConflict)
	var p admission.Problem
	mustOK(t, novelty.Decode(r.raw[admission.ProblemPath], &p))
	equal(t, p.RunID, x.id)
}
