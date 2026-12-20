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
	if len(entries) != 9 || entries[1].PrevEntrySHA256 != first.Digest() {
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
	p.LedgerHeadSeq, p.LedgerHeadSHA256 = 9, entries[8].Digest()
	must(t, p.checkHead(entries))
	if p.checkHead(entries[:8]) == nil {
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

func TestLegacyAttestation(t *testing.T) {
	auth := testAuthority(t)
	h := digest([]byte("fixture"))
	a := LegacyRunAttestation{SchemaVersion: LegacyRunAttestationSchema, RunID: "old", ChallengeSHA256: h, AuditReceiptSHA256: h, RunMetaSHA256: h, GuardStateSHA256: h, SourceSolutionSHA256: h, SourceProverFamily: "openai", SourceContributingFamilies: []string{"openai"}, SourceAuthoritative: true, LegacyEngineVersion: "0.3.0"}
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
