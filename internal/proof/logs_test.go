package proof

import (
	"bytes"
	"encoding/base64"
	"os"
	"path/filepath"
	"sync"
	"testing"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
)

func testAuthority(t testing.TB) Authority {
	t.Helper()
	dir := t.TempDir()
	must(t, os.Chmod(dir, 0700))
	k := testkeys.New(t)
	for _, name := range []string{"owner", "sweep"} {
		writeTest(t, filepath.Join(dir, "keys", name+".ed25519"), []byte(base64.StdEncoding.EncodeToString(k.Priv[name])+"\n"))
	}
	return Authority{dir, k.P}
}

func TestAppendOnlyEvidence(t *testing.T) {
	root := t.TempDir()
	must(t, InitProofLogs(root))
	ref := StatementRef{"node", 2, digest([]byte("False"))}
	screen := SubLemmaScreenRecord{SchemaVersion: SubLemmaScreenSchema, StatementRef: ref, BranchID: "b01", Verdict: "falsified", SolverBackend: "z3", IRSHA256: digest([]byte("ir")), SandboxEnforced: true, TimestampUTC: testTime}
	if AppendFalsify(root, screen) == nil {
		t.Fatal("unreplayed witness")
	}
	screen.WitnessReplayed = true
	screen.Witness = map[string]string{}
	screen.KernelReplaySHA256 = digest([]byte("replay"))
	must(t, AppendFalsify(root, screen))
	event := ObstructionEvent{SchemaVersion: ObstructionSchema, StatementRef: ref, ObstructionID: "o1", BranchID: "b01", Reason: "falsified", TimestampUTC: testTime}
	must(t, AppendObstruction(root, event))
	must(t, InitProofLogs(root))
	for file, v := range map[string]any{falsifyName: screen, obstructionsName: event} {
		got := readTest(t, filepath.Join(root, proofDir, file))
		if !bytes.Equal(got, append(canonical(t, v), '\n')) {
			t.Fatal("changed log", file)
		}
	}
	must(t, os.Link(filepath.Join(root, proofDir, obstructionsName), filepath.Join(root, "alias")))
	if AppendObstruction(root, event) == nil {
		t.Fatal("hardlink append")
	}
}

func TestConcurrentLedgerAndTampering(t *testing.T) {
	root, auth := t.TempDir(), testAuthority(t)
	e := RunLedgerEntry{RunID: "run", Event: "contributor_enrolled", Family: "openai"}
	first, err := AppendRunLedger(root, auth, e)
	must(t, err)
	if _, err = AppendRunLedger(root, auth, first); err == nil {
		t.Fatal("replayed signed event")
	}
	_, err = AppendRunLedger(root, auth, RunLedgerEntry{RunID: "run", Event: "epoch_reserved", Epoch: 1, Role: "fast_pass"})
	must(t, err)
	var wg sync.WaitGroup
	for i := range 8 {
		wg.Go(func() {
			_, err := AppendRunLedger(root, auth, RunLedgerEntry{RunID: "run", Event: "worker_launched", Family: "openai", ControllerTabID: string(rune('a' + i))})
			if err != nil {
				t.Error(err)
			}
		})
	}
	wg.Wait()
	entries, err := VerifyRunLedger(root, auth.Policy, "run")
	must(t, err)
	if len(entries) != 10 || entries[1].PrevEntrySHA256 != first.Digest() {
		t.Fatal("lost chain")
	}
	if _, err := VerifyRunLedger(root, auth.Policy, "other"); err == nil {
		t.Fatal("cross-run replay")
	}
	if _, err := VerifyRunLedger(root, testAuthority(t).Policy, "run"); err == nil {
		t.Fatal("wrong authority")
	}
	p := ProofProvenance{RunID: "run", LedgerHeadSeq: 1, LedgerHeadSHA256: first.Digest(), ContributingFamilies: []string{"openai"}}
	if p.checkHead(entries) == nil {
		t.Fatal("unsealed worker launch accepted")
	}
	p.LedgerHeadSeq, p.LedgerHeadSHA256 = 10, entries[9].Digest()
	must(t, p.checkHead(entries))
	if p.checkHead(entries[:9]) == nil {
		t.Fatal("truncated tip")
	}
	p.ContributingFamilies = []string{"google"}
	if p.checkHead(entries) == nil {
		t.Fatal("family laundering")
	}
	path := filepath.Join(root, proofDir, ledgerName)
	raw := readTest(t, path)
	lines := bytes.Split(raw, []byte{'\n'})
	for _, bad := range [][]byte{
		raw[:len(raw)-1], append(bytes.Clone(raw), '\n'), bytes.Replace(raw, []byte("openai"), []byte("google"), 1),
		bytes.Join(lines[1:], []byte{'\n'}), append([]byte(" "), raw...), append(bytes.Clone(raw), raw...),
	} {
		writeTest(t, path, bad)
		if _, err := VerifyRunLedger(root, auth.Policy, "run"); err == nil {
			t.Fatal("invalid chain accepted")
		}
		if _, err := AppendRunLedger(root, auth, e); err == nil {
			t.Fatal("appended to invalid chain")
		}
		if !bytes.Equal(readTest(t, path), bad) {
			t.Fatal("rewrote history")
		}
	}
}

func TestLedgerRejectsInvalidSignedPredecessorAndEvents(t *testing.T) {
	auth := testAuthority(t)
	root := prepareRun(t, auth)
	for _, e := range []RunLedgerEntry{
		{Event: "epoch_reserved"}, {Event: "unknown"}, {Event: "import_event"}, {Event: "worker_launched", Family: "google"},
		{Event: "worker_retired"}, {Event: "contributor_enrolled"}, {Event: "contributor_enrolled", Family: "other"},
	} {
		e.RunID = "run"
		if _, err := AppendRunLedger(root, auth, e); err == nil {
			t.Fatal("invalid ledger record", e.Event)
		}
	}
	e, err := AppendRunLedger(root, auth, RunLedgerEntry{RunID: "run", Event: "epoch_reserved", Epoch: 1})
	must(t, err)
	e.PrevEntrySHA256 = digest(nil)
	e.Signature, err = novelty.SignV3(auth.TrustDir, auth.Policy, novelty.V4RunLedger, e)
	must(t, err)
	path := filepath.Join(root, proofDir, ledgerName)
	first, _, _ := bytes.Cut(readTest(t, path), []byte{'\n'})
	writeTest(t, path, bytes.Join([][]byte{first, canonical(t, e), nil}, []byte{'\n'}))
	if _, err := VerifyRunLedger(root, auth.Policy, "run"); err == nil {
		t.Fatal("valid signature on invalid predecessor accepted")
	}
}

func TestPortfolioEventsNeedSignedPortfolioReservation(t *testing.T) {
	for _, mode := range []string{"fast_pass", "", "blueprint_portfolio"} {
		for _, event := range []string{"critic", "critic_reviewed", "open_prover_attempt", "colab_session_settled"} {
			t.Run(mode+"/"+event, func(t *testing.T) {
				f := &portfolioFixture{root: t.TempDir(), auth: testAuthority(t)}
				f.event(t, RunLedgerEntry{Event: "contributor_enrolled", Family: "openai"})
				f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 1, Role: mode})
				launch := RunLedgerEntry{Event: "worker_launched", ControllerTabID: "ar-proof-critic", Epoch: 1, Role: "critic", Family: "openai"}
				switch event {
				case "critic":
					f.event(t, launch)
				case "critic_reviewed":
					f.event(t, launch)
					launch.Event = "worker_retired"
					f.event(t, launch)
					launch.Event, launch.ArtifactSHA256 = event, digest(nil)
					launch.Role = CriticReviewRecord{BranchID: "b01", LineageID: "l01", Verdict: "PASS", BlueprintSHA256: digest(nil)}.LedgerRole()
					f.event(t, launch)
				default:
					f.event(t, RunLedgerEntry{Event: event, Epoch: 1, Role: "leaf-prover", ControllerTabID: "ar-leaf-run00001-call0001", ArtifactSHA256: digest(nil)})
				}
				// Deliberately unusable physical artifacts must not prevent recovery.
				for _, name := range []string{criticDir, leafAuditDir, egressName} {
					writeTest(t, filepath.Join(f.root, proofDir, name), []byte("partial"))
				}
				_, err := VerifyRunLedger(f.root, f.auth.Policy, "run")
				if (err == nil) != (mode == "blueprint_portfolio") {
					t.Fatal(event, mode, err)
				}
			})
		}
	}
}

func TestLedgerArtifactStateMachine(t *testing.T) {
	initial := []RunLedgerEntry{{Event: "contributor_enrolled", Family: "openai"}, {Event: "epoch_reserved", Epoch: 1, Role: "blueprint_portfolio"}}
	launch := RunLedgerEntry{Event: "worker_launched", Epoch: 1, Role: "critic", Family: "openai", ControllerTabID: "ar-proof-1"}
	retire := launch
	retire.Event = "worker_retired"
	review := retire
	review.Event = "critic_reviewed"
	review.ArtifactSHA256 = digest(nil)
	review.Role = CriticReviewRecord{LineageID: "l01", BranchID: "b01", Revision: 0, BlueprintSHA256: digest(nil), Verdict: "PASS"}.LedgerRole()
	settle := RunLedgerEntry{Event: "colab_session_settled", Epoch: 1, ControllerTabID: "ar-leaf-run00001-call0001", ArtifactSHA256: digest([]byte("settle")), Role: "leaf-prover"}
	_, err := ReplayRunLedger(append(initial, launch, retire, review, settle))
	must(t, err)
	second := settle
	second.ArtifactSHA256 = digest([]byte("another"))
	other := review
	other.ControllerTabID = "ar-proof-2"
	wrongEpoch := review
	wrongEpoch.Epoch = 2
	wrongFamily := review
	wrongFamily.Family = "google"
	noncanonical := review
	noncanonical.Role += " "
	badHash := review
	badHash.ArtifactSHA256 = ""
	for _, suffix := range [][]RunLedgerEntry{
		{launch, review}, {launch, retire, other}, {launch, retire, wrongEpoch}, {launch, retire, wrongFamily}, {launch, retire, noncanonical},
		{launch, retire, badHash}, {launch, retire, review, review}, {settle, second}, {{Event: "recovery_interrupted"}, settle},
		{{Event: "simplify_launch"}, launch}, {{Event: "contributor_enrolled", Family: "google"}},
		{{Event: "epoch_reserved", Role: "blueprint_portfolio", Epoch: 3}}, {{Event: "worker_launched", Role: "critic", Family: "google", Epoch: 1, ControllerTabID: "t"}},
	} {
		if _, err := ReplayRunLedger(append(initial, suffix...)); err == nil {
			t.Fatal("invalid ledger suffix", suffix)
		}
	}
	for _, mutate := range []func(*RunLedgerEntry){func(e *RunLedgerEntry) { e.Role = "formalizer" }, func(e *RunLedgerEntry) { e.Family = "deepseek" }, func(e *RunLedgerEntry) { e.ControllerTabID = "bad" }, func(e *RunLedgerEntry) { e.Event = "simplify_launch" }} {
		e := settle
		mutate(&e)
		if e.validateArtifact() == nil {
			t.Fatal("invalid artifact event", e)
		}
	}
}

func TestOnlyTwoContributorsAndLivePCCapacity(t *testing.T) {
	f := &portfolioFixture{root: t.TempDir(), auth: testAuthority(t)}
	for _, family := range []string{"openai", "google"} {
		f.event(t, RunLedgerEntry{Event: "contributor_enrolled", Family: family})
	}
	f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 1, Role: "blueprint_portfolio"})
	if _, err := AppendRunLedger(f.root, f.auth, RunLedgerEntry{RunID: "run", Event: "worker_launched", Family: "openai", Epoch: 1, ControllerTabID: "worker", Role: "formalizer"}); err == nil {
		t.Fatal("one-family PC authorized live worker")
	}
	if !validFamilies("deepseek", []string{"deepseek"}) {
		t.Fatal("sole DeepSeek prover rejected")
	}
	for _, families := range [][]string{{"openai", "openai"}, {"openai", "deepseek"}, {"google", "openai", "deepseek"}} {
		if validFamilies("openai", families) {
			t.Fatal("invalid contributors", families)
		}
	}
}

func TestLegacyAttestation(t *testing.T) {
	auth := testAuthority(t)
	h := digest([]byte("fixture"))
	a := LegacyRunAttestation{SchemaVersion: LegacyRunAttestationSchema, RunID: "old", ChallengeSHA256: h, AuditReceiptSHA256: h, RunMetaSHA256: h, GuardStateSHA256: h, SourceSolutionSHA256: h, SourceProverFamily: "openai", SourceContributingFamilies: []string{"openai"}, SourceAuthoritative: true, LegacyEngineVersion: "0.3.0"}
	modern := a
	modern.SourceProverFamily, modern.SourceContributingFamilies = "deepseek", []string{"deepseek"}
	if modern.Validate() == nil {
		t.Fatal("legacy attestation cannot authorize a new family")
	}
	sig, err := novelty.SignV3(auth.TrustDir, auth.Policy, novelty.V4LegacyRunAttestation, a)
	must(t, err)
	env := LegacyEnvelope{a, sig}
	must(t, env.Verify(auth.Policy))
	for _, mutate := range []func(*LegacyRunAttestation){func(a *LegacyRunAttestation) { a.SourceAuthoritative = false }, func(a *LegacyRunAttestation) { a.SourceSolutionSHA256 = digest(nil) }, func(a *LegacyRunAttestation) { a.SourceContributingFamilies = []string{"google", "openai"} }, func(a *LegacyRunAttestation) { a.LegacyEngineVersion = "0.4.0" }} {
		changed := env
		mutate(&changed.Attestation)
		if changed.Verify(auth.Policy) == nil {
			t.Fatal("changed legacy identity")
		}
	}
}
