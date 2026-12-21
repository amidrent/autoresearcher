package pipeline

import (
	"crypto/ed25519"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/tablecheck"
	"autoresearcher/internal/v6/verifier"
)

const (
	challenge = "def reflexive : Prop := ∀ n : Nat, n = n\n"
	solution  = "import Challenge\nnamespace Solution.Main\ntheorem reflexive : ∀ n : Nat, n = n := by intro n; rfl\nend Solution.Main\n"
	mainPath  = solutionDir + "/Main.lean"
	metric    = "06_paper/metrics.json"
	paperTeX  = `\section{Proof}\label{thm:main}
% \begin{table}\label{tab:fake}\end{table}
\begin{table}
\label{tab:points} % \label{tab:duplicate}
\begin{tabular}{lr}
N & points \\
1 & 10 \\
\end{tabular}
\end{table}`
)

func must(t testing.TB, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

func load(t testing.TB, path string) []byte {
	t.Helper()
	b, err := os.ReadFile(path)
	must(t, err)
	return b
}

func artifact[T any](t testing.TB, r *runfixture.Run, path string) T {
	t.Helper()
	var out T
	must(t, novelty.Decode(load(t, r.Path(path)), &out))
	return out
}

func admit(t testing.TB, r *runfixture.Run) {
	t.Helper()
	r.WriteProblem(t)
	s, err := admission.Admit(r.Dir, r.K.Config.PolicyPath)
	must(t, err)
	if !s.Admitted() {
		t.Fatal(s)
	}
}

func sample(t testing.TB) *runfixture.Run {
	t.Helper()
	r := runfixture.New(t)
	r.K.P.ModelFamilyMap["claude-opus-5-5-high"] = "anthropic"
	r.K.P.AllowedRedTeamFamilies = []string{"google", "openai"}
	testkeys.Write(t, r.K.Config.PolicyPath, r.K.P)
	r.P.RunID, r.P.ProblemID = "run-reflexive", "nat-refl"
	r.P.Title, r.P.Statement = "Reflexivity", "Each natural number equals itself."
	r.P.TargetDecl, r.P.ChallengeDecl, r.P.CanonicalParams = "reflexive", "", map[string]any{}
	r.P.ChallengeSHA256 = runfixture.Hash([]byte(challenge))
	r.Put(t, admission.ChallengePath, []byte(challenge))
	r.Rebind(t)
	fixtureAuthority(t, r)
	return r
}

const (
	deepSeekModel = "deepseek-v4.1-flash"
	heliumModel   = "google-ai-ultra/gemini-helium"
)

// Upgrade only this run's ephemeral trust root. Do not reissue any evidence:
// historical runs must still validate with their original five keys and bytes.
func upgradeFixtureV3(t testing.TB, r *runfixture.Run) {
	t.Helper()
	old := r.K.P
	pub, priv, err := ed25519.GenerateKey(nil)
	must(t, err)
	r.K.Priv["deepseek"] = priv
	p := &r.K.P
	p.SchemaVersion, p.MaxTTLHours = 3, 24
	p.RedTeamPubs = maps.Clone(old.RedTeamPubs)
	p.RedTeamPubs["deepseek"] = pub
	p.ModelFamilyMap = map[string]string{
		"gemini-4-neon": "google", v3OpenAI: "openai", "gpt-6.3-astra": "openai", v3Anthropic: "anthropic", deepSeekModel: "deepseek",
	}
	p.AuxModelFamilyMap = map[string]string{heliumModel: "google", "gemini-helium": "google"}
	p.AllowedRedTeamFamilies = []string{"google", "openai", "deepseek"}
	p.PriorPolicies = []novelty.PriorPolicy{{
		SchemaVersion: old.SchemaVersion, Families: []string{"anthropic", "google", "openai"},
		ModelFamilyMap: old.ModelFamilyMap, AllowedRedTeamFamilies: old.AllowedRedTeamFamilies,
		MaxTTLHours: old.MaxTTLHours, Skew: old.Skew,
	}}
	testkeys.Write(t, r.K.Config.PolicyPath, *p)
	fixtureAuthority(t, r)
}

func moonshotPaperV3(t *testing.T, strategist string) *paperFixture {
	t.Helper()
	r := sample(t)
	upgradeFixtureV3(t, r)
	r.P.ProverFamily, r.P.ProverModel, r.P.ReviewerFamily = "openai", v3OpenAI, "google"
	extracts := fmt.Sprintf("canonical_id: doi:10.1234/one\nsource_pdf_sha256: %s\nverified_pages: [3, 4]\n%s\n\n- DOI `10.1234/two`. Physical pp. 8–10, SHA-256 `%s`. Other evidence.\n", digest([]byte("one")), v3Quote, digest([]byte("two")))
	r.Put(t, admission.ExtractsPath, []byte(extracts))
	r.Rebind(t)
	moonshot(t, r)
	sealFixture(t, r, verified(r), map[string][]byte{"Solution/Main.lean": []byte(solution)}, strategist, true)
	stage := checkedProof(t, r)
	must(t, stage.checkAudit())
	must(t, stage.inventoryProof())
	mode := paper.ModeDecision{SchemaVersion: paper.ModeDecisionSchema, VenueProfile: "formal-math", ProofProfileSHA256: digest(v3Bytes(t, stage.profile)),
		Family: "google", Model: "gemini-4-neon", SessionID: "router", Mode: paper.FullProof, Rationale: "The proof is short.",
		ProofAllocation: paper.ProofAllocation{MainText: []string{stage.profile.ResolvedProofDecl}}}
	if strategist == "google" {
		mode.Family, mode.Model = "deepseek", deepSeekModel
	}
	return &paperFixture{Run: r, t: t, profile: stage.profile, mode: mode}
}

func moonshot(t testing.TB, r *runfixture.Run) {
	t.Helper()
	if r.K.P.SchemaVersion != 3 {
		upgradeFixtureV3(t, r)
	}
	r.P.ProverFamily, r.P.ProverModel, r.P.ReviewerFamily = "openai", v3OpenAI, "google"
	r.Rebind(t)
	admitMoonshot(t, r)
}

// Archive and old journal tests retain their original family and policy.
func admitMoonshot(t testing.TB, r *runfixture.Run) {
	t.Helper()
	r.P.Mode = admission.Moonshot
	r.P.BudgetCap = admission.BudgetCap{MaxWallMinutes: 1, MaxWaves: 3, StallWaves: 1, RequireBarrierArtifactOnStop: true}
	admit(t, r)
}

func verified(r *runfixture.Run) verifier.Receipt {
	return verifier.Receipt{
		SchemaVersion: "ar-v6.audit.v1", Status: "verified", SandboxBackend: "bwrap-unshare-net",
		SandboxEnforced: true, ComparatorPass: true, LeancheckerPass: true, LeanVersion: "Lean 4",
		ChallengePath: admission.ChallengePath, ChallengeSHA256: r.P.ChallengeSHA256, TargetDecl: r.P.TargetDecl,
		ChallengeDecl: "reflexive", ResolvedGoalDecl: "reflexive", ResolvedProofDecl: "Solution.Main.reflexive",
		SolutionFiles: []verifier.FileDigest{{Path: "Solution/Main.lean", SHA256: runfixture.Hash([]byte(solution)), LOC: 4}},
		Axioms:        []string{}, TimestampUTC: time.Now().UTC().Format(time.RFC3339), ElapsedMS: 1,
	}
}

func fixtureAuthority(t testing.TB, r *runfixture.Run) proof.Authority {
	t.Helper()
	trust := filepath.Dir(r.K.Config.PolicyPath)
	must(t, os.Chmod(trust, 0700))
	must(t, os.MkdirAll(filepath.Join(trust, "keys"), 0700))
	for role, k := range r.K.Priv {
		if role != "sweep" && role != "owner" {
			role = "redteam-" + role
		}
		must(t, os.WriteFile(filepath.Join(trust, "keys", role+".ed25519"), []byte(base64.StdEncoding.EncodeToString(k)+"\n"), 0600))
	}
	return proof.Authority{TrustDir: trust, Policy: r.K.P}
}

func sealFixture(t testing.TB, r *runfixture.Run, rec verifier.Receipt, files map[string][]byte, strategist string, authoritative bool) {
	t.Helper()
	auth := fixtureAuthority(t, r)
	must(t, proof.InitProofLogs(r.Dir))
	must(t, proof.InitVault(r.Dir))
	families, err := verifyProofFamilies(r.P, strategist, r.K.P)
	must(t, err)
	for _, family := range families {
		_, err := proof.AppendRunLedger(r.Dir, auth, proof.RunLedgerEntry{RunID: r.P.RunID, Event: "contributor_enrolled", Family: family})
		must(t, err)
	}
	_, err = proof.AppendRunLedger(r.Dir, auth, proof.RunLedgerEntry{RunID: r.P.RunID, Event: "epoch_reserved", Epoch: 1, Role: portfolio})
	must(t, err)
	graph, err := importGraph(files, rec.ResolvedProofDecl)
	must(t, err)
	graph.CheckpointEvent = "proof_verified"
	meta := RunMeta{ProverFamily: r.P.ProverFamily, ContributingFamilies: families, StrategistFamily: strategist,
		Stage4Mode: "blueprint_portfolio", SimplifyOutcome: "pending", Status: proved, WallMinutes: min(2, r.P.BudgetCap.MaxWallMinutes), WavesUsed: 1}
	// Exercise the verifier's indented wire including the final newline.
	raw, err := json.MarshalIndent(rec, "", "  ")
	must(t, err)
	gen, err := generationFor(meta, GuardState{WavesCompleted: 1, Status: proved}, graph, files, append(raw, '\n'), r.P.RunID, r.P.ChallengeSHA256)
	must(t, err)
	gen.Provenance.Authoritative = authoritative
	must(t, proof.CommitGeneration(r.Dir, auth, gen))
}

func proofFixture(t testing.TB) *runfixture.Run {
	t.Helper()
	r := sample(t)
	sealFixture(t, r, verified(r), map[string][]byte{"Solution/Main.lean": []byte(solution)}, "", true)
	return r
}

func attestFixture(t testing.TB, r *runfixture.Run) {
	t.Helper()
	hash := func(path string) string { return digest(load(t, r.Path(path))) }
	sol, err := solutionDigest(map[string][]byte{"Solution/Main.lean": load(t, r.Path(mainPath))})
	must(t, err)
	a := proof.LegacyRunAttestation{SchemaVersion: proof.LegacyRunAttestationSchema, RunID: r.P.RunID, ChallengeSHA256: r.P.ChallengeSHA256,
		AuditReceiptSHA256: hash(auditPath), RunMetaSHA256: hash(metaPath), GuardStateSHA256: hash(guardPath), SourceSolutionSHA256: sol,
		SourceProverFamily: r.P.ProverFamily, SourceContributingFamilies: []string{r.P.ProverFamily}, SourceAuthoritative: true, LegacyEngineVersion: "0.3.0"}
	sig, err := novelty.SignV3(filepath.Dir(r.K.Config.PolicyPath), r.K.P, novelty.V4LegacyRunAttestation, a)
	must(t, err)
	testkeys.Write(t, r.Path(legacyPath), proof.LegacyEnvelope{Attestation: a, Signature: sig})
}

func historicalProof(t testing.TB) *runfixture.Run {
	t.Helper()
	r := sample(t)
	fixtureAuthority(t, r)
	must(t, os.MkdirAll(r.Path(solutionDir), 0700))
	must(t, os.Mkdir(r.Path(verifyDir), 0700))
	r.Put(t, mainPath, []byte(solution))
	testkeys.Write(t, r.Path(guardPath), GuardState{WavesCompleted: 1})
	testkeys.Write(t, r.Path(metaPath), RunMeta{ProverFamily: r.P.ProverFamily, Status: proved, WallMinutes: 2, WavesUsed: 1})
	// Mirror verifier.writeReceipt's encoding/json v1 wire, not a new DTO.
	data, err := json.MarshalIndent(verified(r), "", "  ")
	must(t, err)
	r.Put(t, auditPath, append(data, '\n'))
	attestFixture(t, r)
	return r
}

// Legacy fixtures exercise the original v1 checks only through authenticated
// archive replay. Never set the archival bit directly, even in a test.
func checkedArchiveProof(t testing.TB, f *runfixture.Run) *run {
	t.Helper()
	root, err := openDir(f.Dir)
	must(t, err)
	t.Cleanup(func() { root.Close() })
	r := &run{root: root, policyPath: f.K.Config.PolicyPath}
	must(t, r.intake())
	must(t, r.clearance(t.Context(), archive(t, f, f.P.TargetDecl)))
	must(t, r.proof())
	return r
}

func stoppedFixture(t testing.TB, f *runfixture.Run) {
	t.Helper()
	root, err := openDir(f.Dir)
	must(t, err)
	defer root.Close()
	r := &run{root: root, policyPath: f.K.Config.PolicyPath}
	must(t, r.liveAdmission(t.Context()))
	r.lease, err = proof.AcquireRunMutationExclusive(f.Dir)
	must(t, err)
	defer r.lease.Close()
	e, err := r.newProofEngine(proofOptions(f, ""), engineServices{}, time.Minute)
	must(t, err)
	e.pin, err = proof.PinDir(f.Dir)
	must(t, err)
	defer e.pin.Close()
	e.leaseInfo, err = inspect(root, proofDir+"/.run_mutation.lock")
	must(t, err)
	must(t, e.bootstrap())
	must(t, e.reserveEpoch())
	e.guard.ConsecutiveStallWaves = 1
	if _, err := e.exhausted(time.Minute); err != ErrGuardStop {
		t.Fatal(err)
	}
}

func legacyComplete(t testing.TB) *runfixture.Run {
	t.Helper()
	r := historicalProof(t)
	admit(t, r)
	must(t, os.MkdirAll(r.Path("06_paper/explorer"), 0700))
	must(t, os.Mkdir(r.Path("07_referee"), 0700))
	r.Put(t, texPath, []byte(paperTeX))
	r.Put(t, pdfPath, []byte("%PDF-1.7\n"+strings.Repeat("x", 1025)+"\n%%EOF\n"))
	r.Put(t, htmlPath, []byte("<p>"+r.P.ChallengeSHA256+"</p>"))
	hash := func(path string) string { return runfixture.Hash(load(t, r.Path(path))) }
	claim := Claim{PaperClaimID: "main", TeXLabel: "thm:main", LeanDecl: r.P.TargetDecl, AuditReceiptSHA256: hash(auditPath)}
	testkeys.Write(t, r.Path(claimsPath), ClaimMap{SchemaVersion: "ar.claim_map.v1", Claims: []Claim{claim}})
	cell := tablecheck.Cell{Row: "1", Col: 2, Expected: "10", Rule: tablecheck.Rule{Mode: "exact_int"}}
	m := tablecheck.Metrics{Version: "ar.metrics.v1", Producer: "grid", Digest: hash(admission.ScriptPath),
		Tables: []tablecheck.Table{{Label: "tab:points", Cells: []tablecheck.Cell{cell}}}}
	testkeys.Write(t, r.Path(metric), m)
	build := BuildMeta{SchemaVersion: "ar.paper_build.v1", PaperTeXSHA256: hash(texPath), PaperPDFSHA256: hash(pdfPath),
		ExplorerHTMLSHA256: hash(htmlPath), TableChecks: []TableCheck{{Producer: "grid", MetricsPath: metric, Label: "tab:points"}}}
	testkeys.Write(t, r.Path(buildPath), build)
	r.Put(t, defensePath, []byte(strings.Repeat("Защита доказательства. ", 10)))
	r.Put(t, formalistReport, []byte("Formal review\nVerdict: APPROVE\n"))
	r.Put(t, refereeReport, []byte("Editorial verdict: READY_FOR_ARXIV."))
	bindings := Bindings{build.PaperTeXSHA256, build.PaperPDFSHA256, hash(claimsPath), hash(auditPath)}
	formal := Review{bindings, "gpt-6.3-astra-persistent", "first", "APPROVE", hash(formalistReport)}
	siam := Review{bindings, "claude-opus-5-5-high", "second", "READY_FOR_ARXIV", hash(refereeReport)}
	testkeys.Write(t, r.Path(formalistPath), FormalistAudit{formal, "openai"})
	testkeys.Write(t, r.Path(refereePath), RefereeAudit{siam, "anthropic"})
	return r
}

func runCheck(t *testing.T, r *runfixture.Run, through, failed int, manifest string) {
	t.Helper()
	opts := CheckOptions{RunDir: r.Dir, PolicyPath: r.K.Config.PolicyPath, ThroughStage: through, ArchiveManifest: manifest}
	got, err := Check(t.Context(), opts)
	if got.FailedStage != failed || (err == nil) != (failed == 0) || (got.Status == "PASS") != (failed == 0) || (got.Mode == "archival") != (manifest != "") {
		t.Fatalf("through %d, want failed stage %d: %+v, %v", through, failed, got, err)
	}
}

func archive(t testing.TB, r *runfixture.Run, target string) string {
	t.Helper()
	path := filepath.Join(t.TempDir(), "archive.json")
	m := novelty.ArchiveManifest{SchemaVersion: 3, Entries: []novelty.ArchiveEntry{{ChallengeSHA256: r.P.ChallengeSHA256, TargetDecl: target}}}
	testkeys.Write(t, path, novelty.ArchiveEnvelope{Manifest: m, Signature: testkeys.SignArchive(r.K.Priv["owner"], m)})
	return path
}
