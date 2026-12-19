package studio

import (
	"context"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/pipeline"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/tablecheck"
	"autoresearcher/internal/v6/verifier"
	"autoresearcher/internal/version"
)

func scriptAt(t *testing.T, dir, name, script string) string {
	t.Helper()
	path := filepath.Join(dir, name)
	mustOK(t, os.WriteFile(path, []byte("#!/bin/sh\nset -eu\n"+script+"\n"), 0700))
	return path
}

func recordedRunner(t *testing.T, x exampleRun) RunnerConfig {
	t.Helper()
	bin := t.TempDir()
	t.Setenv("ARG_LOG", filepath.Join(bin, "arguments"))
	ar := scriptAt(t, bin, "pipeline tool", `printf '%s\n' "$@" > "$ARG_LOG"
if [ "$1" = proof-run ]; then exec sleep 30; fi`)
	return RunnerConfig{ARBin: ar, ClearancePolicy: x.policy, LeanRoot: filepath.Join(bin, "lean root"), TelemetryDB: filepath.Join(bin, "guard.db"), PaperCommand: ar}
}

func recordedArgs(t *testing.T, want ...string) {
	t.Helper()
	deadline := time.Now().Add(3 * time.Second)
	path := os.Getenv("ARG_LOG")
	for {
		data, _ := os.ReadFile(path)
		if string(data) == strings.Join(want, "\n")+"\n" {
			return
		}
		if time.Now().After(deadline) {
			t.Fatalf("argv mismatch: %q, want %q", data, want)
		}
		time.Sleep(time.Millisecond)
	}
}

func TestLocalCommandsStopAndRejectExtraStages(t *testing.T) {
	x := newExample(t)
	cfg := recordedRunner(t, x)
	a := NewLocalCLIAdapter(cfg)
	t.Cleanup(a.Close)
	l := Launch{ID: x.id, RunDir: x.path(""), Stage: "admit", Cap: Budget{8, 240}, Budget: Budget{2, 10}}
	mustOK(t, a.Start(t.Context(), l))
	recordedArgs(t, "admit", "--run-dir", l.RunDir, "--clearance-policy", x.policy)
	l.Stage = "proof-run"
	mustOK(t, a.Start(t.Context(), l))
	equal(t, a.Running(x.id), true)
	recordedArgs(t, "proof-run", "--run-dir", l.RunDir, "--clearance-policy", x.policy, "--lean-root", cfg.LeanRoot, "--telemetry-db", cfg.TelemetryDB, "--max-waves-override", "2", "--max-wall-minutes-override", "10")
	wantErr(t, a.Start(t.Context(), l), errRunner)
	mustOK(t, a.Stop(t.Context(), x.id))
	equal(t, a.Running(x.id), false)
	wantErr(t, a.Stop(t.Context(), x.id), errRunner)
	for _, b := range []Budget{{-1, 1}, {9, 1}, {1, -1}, {1, 241}} {
		l.Budget = b
		wantErr(t, a.Start(t.Context(), l), ErrInvalidBudget)
	}
	for _, stage := range []string{"publish", "proof-run --worker-cmd", "pipeline-check", ""} {
		l.Stage = stage
		wantErr(t, a.Start(t.Context(), l), ErrInvalidRecord)
	}
}

func TestAdapterCapabilitiesAndConfiguration(t *testing.T) {
	x := newExample(t)
	cfg := recordedRunner(t, x)
	l := Launch{ID: x.id, RunDir: x.path(""), Stage: "proof-run"}
	ro := ReadOnlyAdapter{}
	wantErr(t, ro.Start(t.Context(), l), errRunner)
	wantErr(t, ro.Stop(t.Context(), x.id), errRunner)
	a := NewLocalCLIAdapter(RunnerConfig{})
	wantErr(t, a.Start(t.Context(), l), errRunner)
	equal(t, len(a.Capabilities().Stages), 0)
	a = NewLocalCLIAdapter(RunnerConfig{ClearancePolicy: x.policy})
	wantErr(t, a.Start(t.Context(), l), errRunner)
	l.Stage = "paper-run"
	wantErr(t, a.Start(t.Context(), l), errRunner)
	bin := t.TempDir()
	t.Setenv("PATH", bin)
	t.Setenv("HOME", t.TempDir())
	h := NewHerdrAdapter(cfg)
	defer h.Close()
	l.Stage = "proof-run"
	wantErr(t, h.Start(t.Context(), l), errRunner)
	equal(t, h.Capabilities().Mode, "active")
	equal(t, len(h.Capabilities().Stages), 2)
	scriptAt(t, bin, "hc", "exit 1")
	scriptAt(t, bin, "hc-space", "exit 1")
	equal(t, len(h.Capabilities().Stages), 3)
	l.Stage = "admit"
	mustOK(t, h.Start(t.Context(), l))
	for _, c := range []Capabilities{ro.Capabilities(), a.Capabilities(), h.Capabilities()} {
		b, err := json.Marshal(c)
		mustOK(t, err)
		noLeak(t, b)
	}
}

// Unlike the scanner-only fixture, a live Stage 6 check replays the signed
// Stage 4 ledger, graph, generation and baseline audit under the test policy.
func (x exampleRun) paperProof(t *testing.T) paper.ProofProfile {
	t.Helper()
	files := map[string][]byte{"Solution/Core/Main.lean": []byte(exampleSolution)}
	decls, err := paper.SolutionDeclarations(files)
	mustOK(t, err)
	equal(t, len(decls), 1)
	d := decls[0]
	now := time.Now().UTC().Format(time.RFC3339)
	node := proof.ProofNode{
		LeanNode:     proof.LeanNode{ID: "lean:" + d.SolutionKey(), Name: d.Name, Kind: d.Kind, File: d.File, Start: d.LineStart, End: d.LineEnd},
		NodeRevision: 1, LeanStatementSHA256: sha([]byte(d.Signature)), LeanDeclID: d.Name, Status: "verified", Critical: true,
		LiveSourcePath: mainSolution, SourceSHA256: sha(files[d.File]), UpdatedUTC: now,
	}
	receipt := verifier.Receipt{SchemaVersion: "ar-v6.audit.v1", Status: "verified", SandboxBackend: "bwrap-unshare-net", SandboxEnforced: true,
		ComparatorPass: true, LeancheckerPass: true, LeanVersion: "Lean 4", ChallengePath: admission.ChallengePath, ChallengeSHA256: x.signed.P.ChallengeSHA256,
		TargetDecl: exampleTarget, ChallengeDecl: "Example.square", ResolvedGoalDecl: "Example.square", ResolvedProofDecl: exampleTarget,
		SolutionFiles: []verifier.FileDigest{{Path: d.File, SHA256: node.SourceSHA256, LOC: 5}}, Axioms: []string{}, TimestampUTC: now}
	x.sealProof(t, files, node, receipt)
	root, err := os.OpenRoot(x.path(""))
	mustOK(t, err)
	defer root.Close()
	profile, err := paper.AnalyzeProof(root, receipt)
	mustOK(t, err)
	return profile
}

func (x exampleRun) sealProof(t *testing.T, files map[string][]byte, node proof.ProofNode, receipt verifier.Receipt) {
	t.Helper()
	dir, family := x.path(""), x.signed.P.ProverFamily
	auth := proof.Authority{TrustDir: filepath.Dir(x.policy), Policy: x.signed.K.P}
	mustOK(t, proof.InitProofLogs(dir))
	mustOK(t, proof.InitVault(dir))
	_, err := proof.AppendRunLedger(dir, auth, proof.RunLedgerEntry{RunID: x.id, Event: "contributor_enrolled", Family: family})
	mustOK(t, err)
	_, err = proof.AppendRunLedger(dir, auth, proof.RunLedgerEntry{RunID: x.id, Event: "epoch_reserved", Epoch: 1})
	mustOK(t, err)
	encode := func(v any) []byte {
		t.Helper()
		b, err := novelty.Canonical(v)
		mustOK(t, err)
		return b
	}
	audit := encode(receipt)
	meta := pipeline.RunMeta{Status: "proved", Stage4Mode: "fast_pass", ProverFamily: family, ContributingFamilies: []string{family}, SimplifyOutcome: "pending", WavesUsed: 1, WallMinutes: 1}
	mustOK(t, proof.CommitGeneration(dir, auth, proof.Generation{
		Solution: files, AuditReceipt: audit, RunMeta: encode(meta), GuardState: encode(pipeline.GuardState{Status: meta.Status, WavesCompleted: meta.WavesUsed}),
		ProofGraph:      encode(proof.ProofGraph{SchemaVersion: proof.ProofGraphSchema, GraphVersion: 1, CheckpointEvent: "proof_verified", Phase: "verified", Nodes: []proof.ProofNode{node}}),
		SimplifyState:   encode(proof.SimplifyState{SchemaVersion: proof.SimplifyStateSchema, Status: meta.SimplifyOutcome}),
		SimplifyReceipt: encode(proof.SimplifyReceipt{SchemaVersion: proof.SimplifyReceiptSchema, Outcome: meta.SimplifyOutcome, BaselineAuditSHA256: sha(audit)}),
		Provenance: proof.ProofProvenance{SchemaVersion: proof.ProofProvenanceSchema, EngineVersion: version.BaseVersion(), RunID: x.id,
			ChallengeSHA256: receipt.ChallengeSHA256, ProverFamily: family, ContributingFamilies: meta.ContributingFamilies, Stage4Mode: meta.Stage4Mode, Status: meta.Status, Authoritative: true},
	}))
}

// Only the ephemeral sweep and router keys belong in this test's external trust root.
func (x exampleRun) paperSigner(t *testing.T) func(novelty.V3Domain, any) []byte {
	t.Helper()
	trust := filepath.Dir(x.policy)
	mustOK(t, os.Chmod(trust, 0700))
	mustOK(t, os.Mkdir(filepath.Join(trust, "keys"), 0700))
	for role, name := range map[string]string{"sweep": "sweep", "redteam-openai": "openai"} {
		key := base64.StdEncoding.EncodeToString(x.signed.K.Priv[name])
		mustOK(t, os.WriteFile(filepath.Join(trust, "keys", role+".ed25519"), []byte(key+"\n"), 0600))
	}
	return func(domain novelty.V3Domain, payload any) []byte {
		t.Helper()
		sig, err := novelty.SignV3(trust, x.signed.K.P, domain, payload)
		mustOK(t, err)
		return sig
	}
}

func paperDefense(profile paper.ProofProfile) string {
	var text strings.Builder
	for i := 1; i <= 6; i++ {
		fmt.Fprintf(&text, "## %d. Раздел защиты\n%s\n", i, strings.Repeat("Формула квадрата суммы верна для всех натуральных чисел, включая нуль. ", 3))
		if i == 2 {
			fmt.Fprintf(&text, "Цель `%s`, проверка %s.\n", profile.TargetDecl, profile.AuditReceiptSHA256)
		}
	}
	text.WriteString("Вопрос 1: Как? Ответ: Раскрываем скобки.\nВопрос 2: Для кого? Ответ: Для всех натуральных чисел.\nВопрос 3: Нуль включён? Ответ: Да.\n")
	return text.String()
}

// Seal a single passing C0 attempt. Stage 6 is checked by pipeline.Check,
// not by the Studio scanner or an archival replay.
func completePaperFixture(t *testing.T, x exampleRun) {
	t.Helper()
	const (
		profileFile = "06_paper/proof_profile.json"
		modeFile    = "06_paper/mode_decision.json"
		refsFile    = "06_paper/references.bib"
		pageFile    = "06_paper/pages/page-01.png"
	)
	sign := x.paperSigner(t)
	profile := x.paperProof(t)
	mode := paper.ModeDecision{
		SchemaVersion: paper.ModeDecisionSchema, VenueProfile: "formal-math", ProofProfileSHA256: x.json(t, profileFile, profile),
		Family: "openai", Model: "gpt-6.3-astra-persistent", SessionID: "router", Mode: paper.FullProof,
		Rationale: "The expansion fits in the main text.", ProofAllocation: paper.ProofAllocation{MainText: []string{profile.ResolvedProofDecl}},
	}
	x.json(t, modeFile, paper.ModeDecisionEnvelope{Decision: mode, Signature: sign(novelty.V3ModeDecision, mode)})
	x.write(t, texFile, `\begin{theorem}\label{thm:1}The square identity holds.\end{theorem}`)
	x.write(t, pdfFile, "%PDF-1.7\n"+strings.Repeat("x", 1025)+"\n%%EOF\n")
	x.write(t, pageFile, "\x89PNG\r\n\x1a\n-page-1")
	x.write(t, refsFile, "@article{square,title={Square identity},doi={10.1234/square}}\n")
	x.write(t, defenseFile, paperDefense(profile))
	const draft = `<script>const data = {"challenge_sha256":%q,"audit_receipt_sha256":%q,"audit_status":"pending_pc","statement_audit_sha256":""};</script>`
	x.write(t, draftHTMLFile, fmt.Sprintf(draft, profile.ChallengeSHA256, profile.AuditReceiptSHA256))
	claim := pipeline.Claim{PaperClaimID: "main", TeXLabel: "thm:1", LeanDecl: exampleTarget, AuditReceiptSHA256: profile.AuditReceiptSHA256}
	x.json(t, claimsFile, pipeline.ClaimMap{SchemaVersion: "ar.claim_map.v1", Claims: []pipeline.Claim{claim}})

	inputs := map[string]string{}
	for _, name := range []string{auditFile, texFile, admission.ExtractsPath, claimsFile, modeFile, profileFile, refsFile, defenseFile} {
		inputs[name] = x.digest(t, name)
	}
	meta := paper.BuildMetaV2{
		SchemaVersion: paper.BuildMetaV2Schema, VenueProfile: mode.VenueProfile, ProofProfileSHA256: inputs[profileFile], ModeDecisionSHA256: inputs[modeFile],
		PaperTeXSHA256: inputs[texFile], PaperPDFSHA256: x.digest(t, pdfFile), ExplorerDraftSHA256: x.digest(t, draftHTMLFile),
		ClaimMapSHA256: inputs[claimsFile], DefenseRUSHA256: inputs[defenseFile], ReferencesBibSHA256: inputs[refsFile], SourceExtractsSHA256: inputs[admission.ExtractsPath],
		TableMetricsSHA256: x.json(t, tablesFile, tablecheck.Metrics{Version: "ar.metrics.v1"}),
	}
	meta.BibVerificationSHA256 = x.json(t, "06_paper/bib_verification.json", paper.BibVerification{
		SchemaVersion: paper.BibVerificationSchema, PaperTeXSHA256: meta.PaperTeXSHA256, ReferencesBibSHA256: meta.ReferencesBibSHA256,
		SourceExtractsSHA256: meta.SourceExtractsSHA256, Entries: map[string]paper.BibEntryResult{
			"square": {BibKey: "square", CanonicalID: "doi:10.1234/square", Title: "Square identity", Verified: true},
		},
	})
	pages := []paper.PageRender{{Page: 1, Path: pageFile, SHA256: x.digest(t, pageFile)}}
	meta.PDFVisualLintSHA256 = x.json(t, "06_paper/pdf_visual_lint.json", paper.PDFVisualLint{
		SchemaVersion: paper.PDFVisualLintSchema, PaperTeXSHA256: meta.PaperTeXSHA256, PaperPDFSHA256: meta.PaperPDFSHA256, PageCount: len(pages), Pages: pages,
	})
	attempt := paper.Contour0AttemptReceipt{SchemaVersion: paper.Contour0AttemptSchema, RunID: x.id, Round: 1, Attempt: 1, InputSHA256: inputs, Status: paper.C0Pass}
	attempt.Signature = sign(novelty.V3Contour0Receipt, attempt)
	receipt := paper.Contour0Receipt{
		SchemaVersion: paper.Contour0ReceiptSchema, RunID: x.id, Round: 1, C0Status: paper.C0Pass, SecretRedactionChecked: true, Pages: pages,
		C0AttemptSHA256: x.json(t, "07_referee/rounds/r1/c0_attempt_1.json", attempt), BuildMetaSHA256: x.json(t, buildFile, meta),
	}
	x.json(t, "06_paper/contour0_receipt.json", paper.Contour0Envelope{Receipt: receipt, Signature: sign(novelty.V3Contour0Receipt, receipt)})
}

func TestPaperRequiresStageSixCheck(t *testing.T) {
	x := newExample(t)
	completePaperFixture(t, x)
	cfg := recordedRunner(t, x)
	a := NewLocalCLIAdapter(cfg)
	defer a.Close()
	l := Launch{ID: x.id, RunDir: x.path(""), Stage: "paper-run"}
	report, err := pipeline.Check(t.Context(), pipeline.CheckOptions{RunDir: l.RunDir, PolicyPath: x.policy, ThroughStage: 6})
	mustOK(t, err)
	equal(t, report.Status, "PASS")
	equal(t, report.Mode, "live")
	equal(t, report.ThroughStage, 6)
	mustOK(t, a.Start(t.Context(), l))
	recordedArgs(t, "--run-dir", l.RunDir, "--no-external-publish")
	x.write(t, pdfFile, "%PDF-bad")
	wantErr(t, a.Start(t.Context(), l), errConflict)
}

func testControls(t *testing.T, x exampleRun) (*controls, User) {
	t.Helper()
	a := testAuth(t)
	owner := createTestUser(t, a, "owner", RoleOwner)
	adapter := NewLocalCLIAdapter(recordedRunner(t, x))
	t.Cleanup(adapter.Close)
	return &controls{scanner: scannerAt(t, x.dir, x.policy), db: a.db, runner: adapter}, owner
}

func TestRestartFreshOrChildPreservesParent(t *testing.T) {
	x := newExample(t)
	c, u := testControls(t, x)
	ctx := t.Context()
	act := runAction{id: x.id, actor: u.ID, action: "restart"}
	got, err := c.act(ctx, act)
	mustOK(t, err)
	equal(t, got, actionResult{RunID: x.id})
	equal(t, c.runner.Running(x.id), true)
	x.proof(t)
	x.write(t, "01_intake/nested/note.md", "original")
	before := x.digest(t, admission.ProblemPath)
	proof := x.digest(t, auditFile)
	for _, suffix := range []string{"-r1", "-r2"} {
		child, err := c.act(ctx, act)
		mustOK(t, err)
		equal(t, child, actionResult{RunID: x.id + suffix, RequiresAdmission: true})
		equal(t, c.runner.Running(x.id), false)
		assertChild(t, c, x, child.RunID)
	}
	equal(t, x.digest(t, admission.ProblemPath), before)
	equal(t, x.digest(t, auditFile), proof)
	wantEvents(t, c.db, AuditUserCreated, AuditStageRestarted, AuditChildRunScaffolded, AuditStageRestarted, AuditChildRunScaffolded, AuditStageRestarted)
}

func assertChild(t *testing.T, c *controls, x exampleRun, child string) {
	t.Helper()
	out, err := c.scan(t.Context(), child)
	mustOK(t, err)
	equal(t, out.ParentRunID, x.id)
	equal(t, out.Eligible, false)
	equal(t, out.Stages, [7]string{"complete", "missing", "missing", "missing", "missing", "missing", "missing"})
	dir := filepath.Join(x.dir, child)
	entries, err := os.ReadDir(dir)
	mustOK(t, err)
	equal(t, len(entries), 1)
	equal(t, entries[0].Name(), "01_intake")
	p, err := admission.LoadProblem(dir)
	mustOK(t, err)
	equal(t, p.RunID, child)
	p.RunID = x.id
	parent, err := admission.LoadProblem(x.path(""))
	mustOK(t, err)
	if !reflect.DeepEqual(p, parent) {
		t.Fatal("child changed closed intake fields")
	}
	b, err := os.ReadFile(filepath.Join(dir, "01_intake/nested/note.md"))
	mustOK(t, err)
	equal(t, string(b), "original")
}

func TestOnlyTopLevelRunIDChanges(t *testing.T) {
	raw := `{ "metadata": {"run_id":"parent"}, "run_id" : "parent", "title":"parent" }`
	got, err := withRunID([]byte(raw), "parent-r1")
	mustOK(t, err)
	equal(t, string(got), `{ "metadata": {"run_id":"parent"}, "run_id" : "parent-r1", "title":"parent" }`)
	_, err = withRunID([]byte(`{"metadata":{"run_id":"parent"}}`), "child")
	wantErr(t, err, errConflict)
}

func TestScaffoldFailureLeavesNoVisibleChild(t *testing.T) {
	x := newExample(t)
	c, u := testControls(t, x)
	x.write(t, metaFile, `{"status":"budget_exhausted"}`)
	act := runAction{id: x.id, actor: u.ID, action: "restart"}
	mustOK(t, os.Symlink("Challenge.lean", x.path("01_intake/alias")))
	_, err := c.act(t.Context(), act)
	wantErr(t, err, errArtifact)
	mustOK(t, os.Remove(x.path("01_intake/alias")))
	_, err = c.db.sql.Exec(`CREATE TRIGGER reject_lineage BEFORE INSERT ON run_lineage BEGIN SELECT RAISE(ABORT,'injection'); END;`)
	mustOK(t, err)
	_, err = c.act(t.Context(), act)
	if err == nil {
		t.Fatal("expected lineage failure")
	}
	entries, err := os.ReadDir(x.dir)
	mustOK(t, err)
	equal(t, len(entries), 1)
	wantEvents(t, c.db, AuditUserCreated)
}

func TestRunnerCancellationAndClose(t *testing.T) {
	x := newExample(t)
	cfg := recordedRunner(t, x)
	a := NewLocalCLIAdapter(cfg)
	l := Launch{ID: x.id, RunDir: x.path(""), Stage: "proof-run"}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	wantErr(t, a.Start(ctx, l), context.Canceled)
	mustOK(t, a.Start(t.Context(), l))
	a.Close()
	equal(t, a.Running(x.id), false)
	wantErr(t, a.Start(t.Context(), l), errRunner)
}
