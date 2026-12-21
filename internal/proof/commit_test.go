package proof

import (
	"bytes"
	"crypto/ed25519"
	"encoding/base64"
	"errors"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
	"autoresearcher/internal/version"
)

func prepareRun(t *testing.T, auth Authority) string {
	t.Helper()
	root := t.TempDir()
	must(t, InitProofLogs(root))
	must(t, InitVault(root))
	_, err := AppendRunLedger(root, auth, RunLedgerEntry{RunID: "run", Event: "import_event", Family: "openai"})
	must(t, err)
	return root
}

func testGeneration(t *testing.T, v int) Generation {
	t.Helper()
	challenge := digest([]byte(testChallenge))
	g := Generation{Solution: map[string][]byte{}, Provenance: ProofProvenance{SchemaVersion: ProofProvenanceSchema, EngineVersion: version.BaseVersion(), RunID: "run", ChallengeSHA256: challenge, ProverFamily: "openai", ContributingFamilies: []string{"google", "openai"}, Stage4Mode: "imported_verified", Status: "proved", Authoritative: true}}
	graph := sampleGraph()
	graph.Phase, graph.GraphVersion, graph.CheckpointEvent = "verified", v, "promoted"
	audit := verifier.Receipt{SchemaVersion: "ar-v6.audit.v1", Status: "verified", ChallengeSHA256: challenge, TargetDecl: "target", SandboxEnforced: true, SandboxBackend: "bwrap-unshare-net", ComparatorPass: true, LeancheckerPass: true}
	for i, name := range []string{"Solution/Main.lean", fmt.Sprintf("Solution/Sub/Fact%d.lean", v)} {
		body := []byte(fmt.Sprintf("theorem t%d : True := trivial -- %d\n", i, v))
		g.Solution[name] = body
		audit.SolutionFiles = append(audit.SolutionFiles, verifier.FileDigest{Path: name, SHA256: digest(body), LOC: 1})
		n := &graph.Nodes[i]
		n.File, n.LiveSourcePath, n.Start, n.End, n.Status, n.SourceSHA256 = name, "04_proof/"+name, 1, 1, "verified", digest(body)
	}
	g.AuditReceipt = canonical(t, audit)
	g.ProofGraph = canonical(t, graph)
	g.GuardState = canonical(t, map[string]int{"waves_completed": v, "consecutive_stall_waves": 0, "best_sorry_count": 0})
	outcome := "pending"
	if v > 1 {
		outcome = "tier1_only"
	}
	g.RunMeta = canonical(t, generationMeta{ProverFamily: "openai", ContributingFamilies: g.Provenance.ContributingFamilies, Stage4Mode: "imported_verified", Status: "proved", WallMinutes: v, WavesUsed: v, SimplifyOutcome: outcome})
	g.SimplifyState = canonical(t, SimplifyState{SchemaVersion: SimplifyStateSchema, Status: outcome, Attempted: v > 1})
	g.SimplifyReceipt = canonical(t, SimplifyReceipt{SchemaVersion: SimplifyReceiptSchema, Outcome: outcome, Attempted: v > 1, BaselineAuditSHA256: digest(g.AuditReceipt), FinalAuditSHA256: digest(g.AuditReceipt), ComparatorPass: true, LeancheckerPass: true, SandboxEnforced: true})
	return g
}

func snapshot(t *testing.T, root string) map[string]string {
	t.Helper()
	m, err := AcquireRunMutationShared(root)
	must(t, err)
	defer m.Close()
	files, _, err := m.liveFiles()
	must(t, err)
	return files.manifest()
}

var simulatedCrash = errors.New("simulated crash")

func interrupt(t *testing.T, root string, auth Authority, g Generation, point string) {
	t.Helper()
	m, err := AcquireRunMutationExclusive(root)
	must(t, err)
	defer m.Close()
	err = m.commit(auth, g, func(boundary string) error {
		if boundary == point {
			return simulatedCrash
		}
		return nil
	})
	if !errors.Is(err, simulatedCrash) {
		t.Fatalf("did not reach %s: %v", point, err)
	}
}

func TestFullGenerationCrashBoundaries(t *testing.T) {
	auth := testAuthority(t)
	points := []string{"snapshot", "staged", "prepared", "old_solution", "new_solution"}
	points = append(points, generationNames...)
	for _, point := range append(points, "committed") {
		t.Run(point, func(t *testing.T) {
			root := prepareRun(t, auth)
			stage := filepath.Join(root, proofDir)
			must(t, CommitGeneration(root, auth, testGeneration(t, 1)))
			before, err := VerifyProvenance(root, auth.Policy)
			must(t, err)
			if before.LedgerHeadSeq != 1 || !before.Authoritative {
				t.Fatal("unbound baseline")
			}
			// An attempted one-shot guard is durable even if the polish fails.
			writeTest(t, filepath.Join(stage, stateName), canonical(t, SimplifyState{SchemaVersion: SimplifyStateSchema, Status: "pending", Attempted: true}))
			old := snapshot(t, root)
			_, err = AppendRunLedger(root, auth, RunLedgerEntry{RunID: "run", Event: "simplify_launch", Family: "google"})
			must(t, err)
			path := filepath.Join(stage, ledgerName)
			original := readTest(t, path)
			st, err := os.Stat(path)
			must(t, err)
			interrupt(t, root, auth, testGeneration(t, 2), point)
			for _, dir := range []string{prevDir, stagedDir} {
				if _, err := os.Lstat(filepath.Join(stage, dir, ledgerName)); !os.IsNotExist(err) {
					t.Fatal("copied append-only ledger")
				}
			}
			prepared := point != "snapshot" && point != "staged"
			if prepared {
				if l, err := AcquireRunMutationShared(root); !errors.Is(err, ErrRecoveryRequired) {
					if l != nil {
						l.Close()
					}
					t.Fatal("torn reader", err)
				}
			}
			must(t, RecoverCommit(root, auth))
			must(t, RecoverCommit(root, auth))
			after, err := VerifyProvenance(root, auth.Policy)
			must(t, err)
			if after.Status != "proved" {
				t.Fatal("lost proof")
			}
			history, err := VerifyRunLedger(root, auth.Policy, "run")
			must(t, err)
			now, err := os.Stat(path)
			must(t, err)
			if !os.SameFile(st, now) || !bytes.HasPrefix(readTest(t, path), original) {
				t.Fatal("ledger truncated or replaced")
			}
			if point == "committed" {
				if after.LedgerHeadSeq != 2 || len(history) != 2 || maps.Equal(old, snapshot(t, root)) {
					t.Fatal("committed Y not preserved")
				}
			} else {
				if after.LedgerHeadSHA256 != before.LedgerHeadSHA256 || !maps.Equal(old, snapshot(t, root)) {
					t.Fatal("torn generation X")
				}
				if prepared && (len(history) != 3 || history[2].Event != "simplify_rollback") {
					t.Fatal("missing or repeated rollback", len(history))
				}
			}
			for _, name := range []string{journalName, prevDir, stagedDir} {
				if _, err := os.Lstat(filepath.Join(stage, name)); !os.IsNotExist(err) {
					t.Fatal("debris", name)
				}
			}
		})
	}
}

func TestFirstCommitRollbackPreservesCheckpoint(t *testing.T) {
	auth := testAuthority(t)
	root := prepareRun(t, auth)
	writeTest(t, filepath.Join(root, proofDir, graphName), canonical(t, sampleGraph()))
	before := snapshot(t, root)
	interrupt(t, root, auth, testGeneration(t, 2), provenanceName)
	must(t, RecoverCommit(root, auth))
	if !maps.Equal(before, snapshot(t, root)) {
		t.Fatal("left first-generation files or lost live checkpoint")
	}
	entries, err := VerifyRunLedger(root, auth.Policy, "run")
	if err != nil || len(entries) != 1 {
		t.Fatal("invented polish history")
	}
}

func TestRunLockReaderFirst(t *testing.T) {
	root := t.TempDir()
	must(t, os.Mkdir(filepath.Join(root, proofDir), 0700))
	reader, err := AcquireRunMutationShared(root)
	must(t, err)
	// A first ordinary reader must create a permanent lock in a writable
	// stage. The export reader must then join that same shared lock.
	export, err := AcquireRunMutationReadOnly(root)
	must(t, err)
	path := filepath.Join(root, proofDir, mutationLock)
	probe, err := os.OpenFile(path, os.O_RDWR, 0)
	must(t, err)
	defer probe.Close()
	blocked := func() {
		t.Helper()
		if err := syscall.Flock(int(probe.Fd()), syscall.LOCK_EX|syscall.LOCK_NB); !errors.Is(err, syscall.EWOULDBLOCK) {
			t.Fatalf("exclusive probe not blocked: %v", err)
		}
	}
	blocked()
	must(t, export.Close())
	blocked()
	started, done := make(chan struct{}), make(chan error, 1)
	go func() {
		close(started)
		writer, err := AcquireRunMutationExclusive(root)
		if err == nil {
			err = writer.Close()
		}
		done <- err
	}()
	<-started
	select {
	case err := <-done:
		t.Fatalf("writer passed first reader: %v", err)
	case <-time.After(40 * time.Millisecond):
	}
	must(t, reader.Close())
	select {
	case err := <-done:
		must(t, err)
	case <-time.After(2 * time.Second):
		t.Fatal("writer did not wake")
	}
	export, err = AcquireRunMutationReadOnly(root)
	must(t, err)
	defer export.Close()
	blocked()
}

func TestReadOnlyRunMutationNeverCreatesLock(t *testing.T) {
	root := t.TempDir()
	dir := filepath.Join(root, proofDir)
	must(t, os.Mkdir(dir, 0700))
	lock := filepath.Join(dir, mutationLock)
	if _, err := AcquireRunMutationReadOnly(root); err == nil {
		t.Fatal("unsealed writable generation accepted")
	}
	check := func() {
		t.Helper()
		before, err := os.Stat(dir)
		must(t, err)
		m, err := AcquireRunMutationReadOnly(root)
		must(t, err)
		if m.lock != nil || !errors.Is(m.check(true), os.ErrPermission) {
			t.Fatal("lockless lease granted mutation rights")
		}
		must(t, m.Close())
		after, err := os.Stat(dir)
		must(t, err)
		if _, err := os.Lstat(lock); !os.IsNotExist(err) || before.Sys().(*syscall.Stat_t).Ctim != after.Sys().(*syscall.Stat_t).Ctim {
			t.Fatal("export lease mutated proof directory")
		}
	}
	must(t, os.Chmod(dir, 0555))
	defer os.Chmod(dir, 0700)
	check()
	must(t, os.Chmod(dir, 0700))
	writeTest(t, filepath.Join(dir, provenanceName), []byte("seal"))
	check()
	must(t, os.Symlink(provenanceName, lock))
	if _, err := AcquireRunMutationReadOnly(root); err == nil {
		t.Fatal("ignored malformed lock")
	}
	must(t, os.Remove(lock))
	writeTest(t, filepath.Join(dir, journalName), []byte("pending"))
	if _, err := AcquireRunMutationReadOnly(root); !errors.Is(err, ErrRecoveryRequired) {
		t.Fatalf("pending journal accepted: %v", err)
	}
}

func TestRunLockReadersAndWriter(t *testing.T) {
	root := t.TempDir()
	writer, err := AcquireRunMutationExclusive(root)
	must(t, err)
	acquired := make(chan *RunMutation, 1)
	started := make(chan struct{})
	go func() {
		close(started)
		m, err := AcquireRunMutationShared(root)
		if err != nil {
			t.Error(err)
		}
		acquired <- m
	}()
	<-started
	select {
	case <-acquired:
		t.Fatal("reader passed exclusive lock")
	case <-time.After(40 * time.Millisecond):
	}
	must(t, writer.Close())
	var first *RunMutation
	select {
	case first = <-acquired:
	case <-time.After(2 * time.Second):
		t.Fatal("reader did not wake")
	}
	defer first.Close()
	second, err := AcquireRunMutationShared(root)
	must(t, err)
	defer second.Close()
	if second.RecoverCommit(Authority{}) == nil || second.CommitGeneration(Authority{}, Generation{}) == nil {
		t.Fatal("shared lock authorized mutation")
	}
}

func TestRecoveryAndGenerationFailClosed(t *testing.T) {
	auth := testAuthority(t)
	root := prepareRun(t, auth)
	must(t, CommitGeneration(root, auth, testGeneration(t, 1)))
	before := snapshot(t, root)
	for _, mutate := range []func(*Generation){
		func(g *Generation) { g.Provenance.Authoritative = false },
		func(g *Generation) { g.Provenance.ContributingFamilies = []string{"openai"} },
		func(g *Generation) { g.Solution["Solution/Main.lean"] = []byte("drift") },
		func(g *Generation) { g.Solution["Solution/../run_ledger.jsonl"] = nil },
		func(g *Generation) { g.Solution["Solution/Extra.lean"] = []byte("extra") },
		func(g *Generation) { g.ProofGraph = testGeneration(t, 1).ProofGraph },
		func(g *Generation) { g.GuardState = nil },
	} {
		g := testGeneration(t, 2)
		mutate(&g)
		if err := CommitGeneration(root, auth, g); err == nil || !maps.Equal(before, snapshot(t, root)) {
			t.Fatal("unsafe promotion")
		}
	}
	interrupt(t, root, auth, testGeneration(t, 2), "new_solution")
	backup := filepath.Join(root, proofDir, prevDir, guardName)
	old := readTest(t, backup)
	writeTest(t, backup, []byte("tamper"))
	if RecoverCommit(root, auth) == nil {
		t.Fatal("corrupt snapshot")
	}
	writeTest(t, backup, old)
	must(t, RecoverCommit(root, auth))
	if !maps.Equal(before, snapshot(t, root)) {
		t.Fatal("repair retry")
	}
	_, err := AppendRunLedger(root, auth, RunLedgerEntry{RunID: "run", Event: "worker_launched", Family: "openai", ControllerTabID: "tab"})
	must(t, err)
	if _, err := VerifyProvenance(root, auth.Policy); err == nil {
		t.Fatal("post-head launch")
	}
}

func TestStoppedGenerationSealsOnlyCompleteEvidence(t *testing.T) {
	auth := testAuthority(t)
	root := prepareRun(t, auth)
	m, err := AcquireRunMutationExclusive(root)
	must(t, err)
	defer m.Close()
	g := testGeneration(t, 1)
	p := g.Provenance
	p.Status, p.Stage4Mode = "barrier_documented", "blueprint_portfolio"
	meta := generationMeta{ProverFamily: p.ProverFamily, ContributingFamilies: p.ContributingFamilies, Status: p.Status, Stage4Mode: p.Stage4Mode, WavesUsed: 1}
	must(t, m.stage.WriteAtomic(metaName, canonical(t, meta)))
	must(t, m.stage.WriteAtomic(guardName, g.GuardState))
	must(t, m.stage.WriteAtomic(graphName, canonical(t, sampleGraph())))
	if m.SealStoppedRun(auth, p) == nil {
		t.Fatal("missing barrier accepted")
	}
	barrier := []byte("# Barrier\nNo winner.\n")
	must(t, m.stage.WriteAtomic("BARRIER_REPORT.md", barrier))
	trace := canonical(t, CitationsTrace{SchemaVersion: CitationsTraceSchema, MaxQueries: 1})
	must(t, m.stage.WriteAtomic("citations_trace.json", trace))
	ref := StatementRef{"node", 1, digest([]byte("False"))}
	must(t, AppendObstruction(root, ObstructionEvent{SchemaVersion: ObstructionSchema, StatementRef: ref, ObstructionID: "o1", BranchID: "b01", Reason: "timeout", TimestampUTC: testTime}))
	must(t, AppendFalsify(root, SubLemmaScreenRecord{SchemaVersion: SubLemmaScreenSchema, StatementRef: ref, BranchID: "b01", Verdict: "inconclusive_timeout", TimestampUTC: testTime}))
	must(t, m.SealStoppedRun(auth, p))
	if m.SealStoppedRun(auth, p) == nil {
		t.Fatal("replaced sealed provenance")
	}
	verified, err := m.VerifyProvenance(auth.Policy)
	must(t, err)
	if verified.CitationsTraceSHA256 != digest(trace) || verified.BarrierReportSHA256 != digest(barrier) {
		t.Fatal("unbound terminal evidence")
	}
	must(t, m.stage.WriteAtomic("BARRIER_REPORT.md", []byte("other")))
	if _, err = m.VerifyProvenance(auth.Policy); err == nil {
		t.Fatal("changed barrier")
	}
}

func TestSharedImmutableArchiveWithoutLock(t *testing.T) {
	root := t.TempDir()
	dir := filepath.Join(root, proofDir)
	must(t, os.Mkdir(dir, 0555))
	defer os.Chmod(dir, 0700)
	m, err := AcquireRunMutationShared(root)
	must(t, err)
	must(t, m.Close())
	if _, err = os.Stat(filepath.Join(dir, mutationLock)); !os.IsNotExist(err) {
		t.Fatal("wrote lock into immutable archive")
	}
	must(t, os.Chmod(dir, 0700))
	must(t, os.Symlink("missing", filepath.Join(dir, mutationLock)))
	if _, err = AcquireRunMutationShared(root); err == nil {
		t.Fatal("bypassed unsafe lock")
	}
}

type portfolioFixture struct {
	root string
	pin  *PinnedDir
	auth Authority
	g    Generation
}

func newPortfolioFixture(t *testing.T) *portfolioFixture {
	t.Helper()
	f := &portfolioFixture{root: t.TempDir(), auth: testAuthority(t), g: testGeneration(t, 1)}
	// Public, deterministic test seed: fixes both inline ledger signatures.
	key := ed25519.NewKeyFromSeed(make([]byte, ed25519.SeedSize))
	f.auth.Policy.SweepPub = key.Public().(ed25519.PublicKey)
	writeTest(t, filepath.Join(f.auth.TrustDir, "keys", "sweep.ed25519"), []byte(base64.StdEncoding.EncodeToString(key)+"\n"))
	pin, err := PinDir(f.root)
	must(t, err)
	f.pin = pin
	t.Cleanup(func() { must(t, pin.Close()) })
	must(t, InitProofLogs(f.root))
	must(t, InitVault(f.root))
	for _, name := range []string{criticDir, leafAuditDir, egressName} {
		if _, err := os.Lstat(filepath.Join(f.root, proofDir, name)); !os.IsNotExist(err) {
			t.Fatal("eager artifact", name)
		}
	}
	f.event(t, RunLedgerEntry{Event: "contributor_enrolled", Family: "openai", Role: "formalizer"})
	f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 1, Role: "blueprint_portfolio"})
	f.g.Provenance.ContributingFamilies = []string{"openai"}
	f.g.Provenance.Stage4Mode = "blueprint_portfolio"
	f.g.RunMeta = canonical(t, generationMeta{ProverFamily: "openai", ContributingFamilies: []string{"openai"}, Stage4Mode: "blueprint_portfolio", Status: "proved", WavesUsed: 1, SimplifyOutcome: "pending"})
	return f
}

func (f *portfolioFixture) event(t *testing.T, e RunLedgerEntry) RunLedgerEntry {
	t.Helper()
	e.RunID = "run"
	if e.TimestampUTC == "" {
		e.TimestampUTC = testTime
	}
	signed, err := AppendRunLedger(f.root, f.auth, e)
	must(t, err)
	return signed
}

func (f *portfolioFixture) record(t *testing.T, r ColabEgressRecord) RunLedgerEntry {
	t.Helper()
	must(t, appendEvidence(f.root, egressName, r))
	if r.Phase == "intent" || r.Phase == "interrupted" {
		return RunLedgerEntry{}
	}
	event := "open_prover_attempt"
	if r.Phase == "session_settled" {
		event = "colab_session_settled"
	}
	return f.event(t, RunLedgerEntry{Event: event, Epoch: r.Epoch, Role: "leaf-prover", ControllerTabID: r.SessionName, ArtifactSHA256: r.EgressEventSHA256, TimestampUTC: r.TimestampUTC})
}

func (f *portfolioFixture) receipt(t *testing.T, a LeafAuditReceipt) string {
	t.Helper()
	raw := canonical(t, a)
	h := digest(raw)
	must(t, f.pin.WriteImmutable(proofDir+"/"+leafAuditDir+"/"+h+".json", raw))
	return h
}

func (f *portfolioFixture) commitVector(t *testing.T) ([]ColabEgressRecord, ProofProvenance) {
	t.Helper()
	i := vectorIntent(t)
	f.record(t, i)
	a := vectorReceipt(i)
	h := f.receipt(t, a)
	c := vectorComplete(i, h)
	attempt := f.record(t, c)
	s := vectorSettlement(i)
	settled := f.record(t, s)
	b := a.Binding(c.EgressEventSHA256)
	// Each hash pins the full canonical bytes, including omitted zeros, array
	// order, the selected zero index and (for ledger entries) the signature.
	if h != "81eab8d206675e57f15f778c5ea620491ccd4494914011ebf56c542d5825b100" ||
		canonicalDigest(i) != "8f171cc74ad7a375863d04f17608e169660843fdf3ed74310e83992f63afb504" ||
		canonicalDigest(c) != "1ee03e355a11e1a493040d3cde64c099f3953eabe26bd2482c76433154b96571" ||
		c.EventDigest() != "1fdde069068c397685e2b32cc604d7f9668253b4dc5e91f92a91e6b816facd1e" ||
		attempt.Digest() != "24ac99415ee4d757c17ebdee481381a6ace83cf41b8db0a6cdb25d4394e02e06" ||
		canonicalDigest(s) != "f7301635384265ef5f984c5b12bf533631aaa43319ea39170ca2d3ff496eb4bc" ||
		s.EventDigest() != "3717577860b64de36747eb91243b3c8b856945aa2e7134c71b0d95f44fdfa983" ||
		settled.Digest() != "fba68e320748ae84e9763d51763f21e5ab8f62a47ed2692f532ddc47477d0e56" ||
		canonicalDigest(b) != "1b312987b3613992bfb7153795fd14e546b21ade9eb3113e14361ae1db3c6e37" {
		t.Fatal("acyclic publication vector drift", h, c.EventDigest(), attempt.Digest(), s.EventDigest(), settled.Digest(), canonicalDigest(b))
	}
	f.g.Provenance.OpenProverModels = []OpenProverAttribution{vectorAttribution(s, 1, b)}
	must(t, CommitGeneration(f.root, f.auth, f.g))
	p, err := VerifyProvenance(f.root, f.auth.Policy)
	must(t, err)
	if p.SchemaVersion != ProofProvenanceSchema || p.ColabEgressSHA256 != "d2b218a6bc2d8c16b00b58c4bb13cc3b47a9670e1e4942d842c9173e557b3efc" || p.OpenProverModels[0].VerifiedLeafBindings[0] != b {
		t.Fatal("unbound publication", p)
	}
	return []ColabEgressRecord{i, c, s}, p
}

func TestAcyclicPublicationAndImmutablePolish(t *testing.T) {
	f := newPortfolioFixture(t)
	_, p := f.commitVector(t)
	next := testGeneration(t, 2)
	next.Provenance = p
	next.GuardState = f.g.GuardState
	var meta generationMeta
	must(t, novelty.Decode(f.g.RunMeta, &meta))
	meta.SimplifyOutcome = "tier1_only"
	next.RunMeta = canonical(t, meta)
	for _, mutate := range []func(*ProofProvenance){
		func(p *ProofProvenance) { p.SchemaVersion = ProofProvenanceSchemaV1 },
		func(p *ProofProvenance) { p.StrategistFamily = "openai" },
		func(p *ProofProvenance) { p.ContributingFamilies = []string{"google", "openai"} },
		func(p *ProofProvenance) { p.CriticReviewsSHA256 = digest(nil) },
		func(p *ProofProvenance) { p.ColabEgressSHA256 = "" },
		func(p *ProofProvenance) { p.OpenProverModels = nil },
		func(p *ProofProvenance) { p.InheritedOpenProverModels = p.OpenProverModels },
	} {
		bad := next
		mutate(&bad.Provenance)
		if CommitGeneration(f.root, f.auth, bad) == nil {
			t.Fatal("changed compute across polish")
		}
	}
	must(t, CommitGeneration(f.root, f.auth, next))
	got, err := VerifyProvenance(f.root, f.auth.Policy)
	must(t, err)
	if got.ColabEgressSHA256 != p.ColabEgressSHA256 || got.AuditReceiptSHA256 == p.AuditReceiptSHA256 {
		t.Fatal("polish lost historical evidence")
	}
}

func (f *portfolioFixture) resign(t *testing.T, p ProofProvenance, rows []ColabEgressRecord, entries []RunLedgerEntry) {
	t.Helper()
	var raw []byte
	for _, r := range rows {
		raw = append(append(raw, canonical(t, r)...), '\n')
	}
	writeTest(t, filepath.Join(f.root, proofDir, egressName), raw)
	p.ColabEgressSHA256 = digest(raw)
	raw = nil
	prev := ""
	for i, e := range entries {
		e.Seq, e.PrevEntrySHA256 = uint64(i+1), prev
		sig, err := novelty.SignV3(f.auth.TrustDir, f.auth.Policy, novelty.V4RunLedger, e)
		must(t, err)
		e.Signature = sig
		raw = append(append(raw, canonical(t, e)...), '\n')
		prev = e.Digest()
	}
	writeTest(t, filepath.Join(f.root, proofDir, ledgerName), raw)
	p.LedgerHeadSeq, p.LedgerHeadSHA256 = uint64(len(entries)), prev
	sig, err := novelty.SignV3(f.auth.TrustDir, f.auth.Policy, novelty.V4ProofMeta, p)
	must(t, err)
	env := ProofEnvelope{p, sig}
	must(t, env.Verify(f.auth.Policy))
	must(t, f.pin.WriteAtomic(proofDir+"/"+provenanceName, canonical(t, env)))
}

func TestResignedEgressTamper(t *testing.T) {
	for _, kind := range []string{"zero-cu", "wrong-cu", "attempt-tab", "settled-tab", "attempt-epoch", "settled-epoch", "missing-settlement", "missing-attempt", "unaccounted-audit", "binding", "reused-call", "wrong-prompt", "empty-log"} {
		t.Run(kind, func(t *testing.T) {
			f := newPortfolioFixture(t)
			rows, p := f.commitVector(t)
			entries, err := VerifyRunLedger(f.root, f.auth.Policy, "run")
			must(t, err)
			switch kind {
			case "zero-cu":
				rows[2].SessionCUMilli = 0
				rows[2].EgressEventSHA256 = rows[2].EventDigest()
				entries[3].ArtifactSHA256 = rows[2].EgressEventSHA256
				p.OpenProverModels[0].CumulativeCUMilli, p.OpenProverModels[0].CumulativeCU = 0, 0
			case "wrong-cu":
				p.OpenProverModels[0].CumulativeCUMilli, p.OpenProverModels[0].CumulativeCU = 52, 0.052
			case "attempt-tab":
				entries[2].ControllerTabID = "ar-leaf-run00001-call0002"
			case "settled-tab":
				entries[3].ControllerTabID = "ar-leaf-run00001-call0002"
			case "attempt-epoch", "settled-epoch":
				pos := 2
				if kind == "settled-epoch" {
					pos = 3
				}
				next := entries[1]
				next.Epoch = 2
				entries[pos].Epoch = 2
				entries = append(entries[:pos:pos], append([]RunLedgerEntry{next}, entries[pos:]...)...)
				if pos == 2 {
					entries[4].Epoch = 2
				}
			case "missing-settlement":
				rows = rows[:2]
				entries = entries[:3]
			case "missing-attempt":
				entries = append(entries[:2], entries[3])
			case "unaccounted-audit":
				a := vectorReceipt(rows[0])
				a.CallID = "call0002"
				f.receipt(t, a)
			case "binding":
				p.OpenProverModels[0].VerifiedLeafBindings[0].CandidateSHA256 = digest(nil)
			case "reused-call":
				rows = []ColabEgressRecord{rows[0], rows[1], rows[0], rows[2]}
			case "wrong-prompt":
				rows[0].PromptSHA256 = digest(nil)
			case "empty-log":
				rows = nil
			}
			f.resign(t, p, rows, entries)
			// The signatures and ledger state machine still pass. Only the
			// post-seal join can reject these self-consistently re-signed files.
			_, err = VerifyRunLedger(f.root, f.auth.Policy, "run")
			must(t, err)
			if _, err = VerifyProvenance(f.root, f.auth.Policy); err == nil {
				t.Fatal("accepted", kind)
			}
		})
	}
}

func TestLeafAuditDirectoryRequiresEgressLog(t *testing.T) {
	f := newPortfolioFixture(t)
	must(t, CommitGeneration(f.root, f.auth, f.g))
	must(t, os.Mkdir(filepath.Join(f.root, proofDir, leafAuditDir), 0700))
	if _, err := VerifyProvenance(f.root, f.auth.Policy); !errors.Is(err, ErrInvalid) {
		t.Fatalf("empty leaf audit directory without egress log: %v", err)
	}
}

func (f *portfolioFixture) stop(t *testing.T, status string, waves int, models []OpenProverAttribution) error {
	t.Helper()
	if status == "interrupted" {
		f.event(t, RunLedgerEntry{Event: "recovery_interrupted", Epoch: waves})
	} else {
		must(t, f.pin.WriteAtomic(proofDir+"/BARRIER_REPORT.md", []byte("# Barrier\nNo winner.\n")))
	}
	p := f.g.Provenance
	p.Status, p.OpenProverModels = status, models
	meta := generationMeta{ProverFamily: p.ProverFamily, ContributingFamilies: p.ContributingFamilies, Stage4Mode: p.Stage4Mode, Status: p.Status, WavesUsed: waves}
	for name, data := range map[string][]byte{metaName: canonical(t, meta), guardName: canonical(t, generationGuard{Status: p.Status, WavesCompleted: waves}), graphName: f.g.ProofGraph} {
		must(t, f.pin.WriteAtomic(proofDir+"/"+name, data))
	}
	lock, err := AcquireRunMutationExclusive(f.root)
	must(t, err)
	defer lock.Close()
	return lock.SealStoppedRun(f.auth, p)
}

func TestPaidBeforeFirstIntentAndOrphanReceipts(t *testing.T) {
	for _, kind := range []string{"pre-inference", "omitted-spend", "zero-attribution", "wrong-status", "orphan", "missing-orphan", "interrupted", "uninitialized-after-intent", "no-terminal"} {
		t.Run(kind, func(t *testing.T) {
			f := newPortfolioFixture(t)
			i := vectorIntent(t)
			s := vectorSettlement(i)
			calls := 0
			switch kind {
			case "pre-inference", "omitted-spend", "zero-attribution", "wrong-status":
				s.EffectiveDtype = "uninitialized"
			default:
				calls = 1
				f.record(t, i)
				if kind == "uninitialized-after-intent" {
					s.EffectiveDtype = "uninitialized"
				}
			}
			s.EgressEventSHA256 = s.EventDigest()
			f.record(t, s)
			if calls > 0 && kind != "no-terminal" {
				r := i
				r.Phase = "interrupted"
				if kind == "orphan" {
					r.OrphanReceiptSHA256 = f.receipt(t, vectorReceipt(i))
				}
				if kind == "missing-orphan" {
					r.OrphanReceiptSHA256 = digest(nil)
				}
				r.EgressEventSHA256 = r.EventDigest()
				f.record(t, r)
			}
			models := []OpenProverAttribution{vectorAttribution(s, calls)}
			if kind == "omitted-spend" {
				models = nil
			}
			if kind == "zero-attribution" {
				models[0].CumulativeCU, models[0].CumulativeCUMilli = 0, 0
			}
			if kind == "wrong-status" {
				f.g.Provenance.OpenProverModels = models
				if CommitGeneration(f.root, f.auth, f.g) == nil {
					t.Fatal("pre-inference crash claimed on proved run")
				}
				return
			}
			err := f.stop(t, "interrupted", 1, models)
			if !oneOf(kind, "pre-inference", "orphan", "interrupted") {
				if err == nil {
					t.Fatal("invalid interruption sealed")
				}
				return
			}
			must(t, err)
			p, err := VerifyProvenance(f.root, f.auth.Policy)
			must(t, err)
			a := p.OpenProverModels[0]
			if p.Status != "interrupted" || a.Calls != calls || a.VerifiedLeaves != 0 || a.CumulativeCUMilli != 51 || p.LedgerHeadSeq != 4 {
				t.Fatal("invented attempt or lost spend", p)
			}
		})
	}
}

func TestRecoveryCanBindExistingCompleteAfterSettling(t *testing.T) {
	f := newPortfolioFixture(t)
	i := vectorIntent(t)
	f.record(t, i)
	complete := vectorComplete(i, "")
	// Crash after complete and before its ledger append. Teardown must be
	// possible before reconciliation of the missing attempt commitment.
	must(t, appendEvidence(f.root, egressName, complete))
	settled := vectorSettlement(i)
	f.record(t, settled)
	f.event(t, RunLedgerEntry{Event: "open_prover_attempt", Role: "leaf-prover", Epoch: 1, ControllerTabID: i.SessionName, ArtifactSHA256: complete.EventDigest()})
	must(t, f.stop(t, "interrupted", 1, []OpenProverAttribution{vectorAttribution(settled, 1)}))
	_, err := VerifyProvenance(f.root, f.auth.Policy)
	must(t, err)
}

func TestReusedSessionAndRepairRoundAccounting(t *testing.T) {
	f := newPortfolioFixture(t)
	i := vectorIntent(t)
	for j := range 2 {
		if j == 1 {
			i.CallID, i.NodeID = "call0002", "leaf2"
		}
		f.record(t, i)
		f.record(t, vectorComplete(i, ""))
	}
	i.Round = 1
	i.PromptSHA256 = digest([]byte("repair"))
	f.record(t, i)
	a := vectorReceipt(i)
	winner := vectorComplete(i, f.receipt(t, a))
	f.record(t, winner)
	s := vectorSettlement(i)
	f.record(t, s)
	f.g.Provenance.OpenProverModels = []OpenProverAttribution{vectorAttribution(s, 3, a.Binding(winner.EventDigest()))}
	must(t, CommitGeneration(f.root, f.auth, f.g))
	p, err := VerifyProvenance(f.root, f.auth.Policy)
	must(t, err)
	if p.LedgerHeadSeq != 6 || p.OpenProverModels[0].VerifiedLeaves != 1 || p.OpenProverModels[0].CumulativeCUMilli != 51 {
		t.Fatal("reused session charged per attempt", p)
	}
}

func (f *portfolioFixture) review(t *testing.T, b BlueprintBranch, epoch, revision int, verdict string) string {
	t.Helper()
	id := fmt.Sprintf("ar-proof-critic-%d-%s-%d", epoch, b.LineageID, revision)
	launch := RunLedgerEntry{Event: "worker_launched", Epoch: epoch, Role: "critic", Family: "openai", ControllerTabID: id}
	f.event(t, launch)
	launch.Event = "worker_retired"
	f.event(t, launch)
	r := CriticReviewRecord{SchemaVersion: CriticReviewSchema, RunID: "run", WaveEpoch: epoch, LineageID: b.LineageID, BranchID: b.BranchID, Revision: revision,
		BlueprintSHA256: b.CanonicalDigest(), CriticFamily: "openai", CriticModel: "served", ControllerTabID: id, Verdict: verdict, Findings: []CriticFinding{}, TimestampUTC: testTime}
	if oneOf(verdict, "CONDITION_DEFECT", "REVISE_SKETCH") {
		r.Findings = []CriticFinding{{Category: "condition_defect", Severity: "major", NodeID: "n", Detail: "Missing hypothesis."}}
	}
	sig, err := novelty.SignV3(f.auth.TrustDir, f.auth.Policy, novelty.V4CriticReview, r)
	must(t, err)
	r.Signature = sig
	raw := canonical(t, r)
	name := fmt.Sprintf("04_proof/critic_reviews/%d_%s_r%d.json", epoch, b.LineageID, revision)
	must(t, f.pin.WriteImmutable(name, raw))
	launch.Event, launch.Role, launch.ArtifactSHA256 = "critic_reviewed", r.LedgerRole(), digest(raw)
	f.event(t, launch)
	return launch.ArtifactSHA256
}

func criticBranch() BlueprintBranch {
	ref := StatementRef{"n", 1, digest([]byte("True"))}
	return BlueprintBranch{BranchID: "b01", LineageID: "l01", StrategySummary: "first", Nodes: []BlueprintNode{{NodeID: "n", NodeRevision: 1, LeanStatement: "True",
		FalsifySpec: SubLemmaCheckSpec{SchemaVersion: SubLemmaCheckSchema, StatementRef: ref, LeanStatement: "True", Kind: "auto"}}}}
}

func (f *portfolioFixture) publishPlan(t *testing.T, branch BlueprintBranch) {
	t.Helper()
	plan := BlueprintPlan{SchemaVersion: BlueprintPlanSchema, Mode: "blueprint", Branches: []BlueprintBranch{branch}}
	must(t, f.pin.WriteAtomic(proofDir+"/"+planName, canonical(t, plan)))
}

func requireUnboundBranch(t *testing.T, err error) {
	t.Helper()
	if !errors.Is(err, ErrInvalid) || !strings.Contains(err.Error(), "unbound blueprint branch") {
		t.Fatalf("expected unbound blueprint branch, got %v", err)
	}
}

func TestCommittedCriticSnapshotStates(t *testing.T) {
	for _, verdict := range []string{"PASS", "INCONCLUSIVE_FALLBACK", "CONDITION_DEFECT", "REVISE_SKETCH"} {
		for _, binding := range []string{"direct", "split"} {
			t.Run(verdict+"/"+binding, func(t *testing.T) {
				f := newPortfolioFixture(t)
				commit := func(revision int) error {
					b := criticBranch()
					hash := f.review(t, b, 1, revision, verdict)
					if binding == "direct" {
						b.CriticReviewSHA256 = hash
					} else {
						b.SplitParentCriticSHA256 = hash
					}
					f.publishPlan(t, b)
					return CommitGeneration(f.root, f.auth, f.g)
				}
				err := commit(0)
				if oneOf(verdict, "CONDITION_DEFECT", "REVISE_SKETCH") {
					requireUnboundBranch(t, err)
					err = commit(1)
				}
				must(t, err)
				_, err = VerifyProvenance(f.root, f.auth.Policy)
				must(t, err)
			})
		}
	}
	f := newPortfolioFixture(t)
	b := criticBranch()
	f.publishPlan(t, b)
	if CommitGeneration(f.root, f.auth, f.g) == nil {
		t.Fatal("unreviewed v2 portfolio accepted without any critic directory")
	}
	r0 := f.review(t, b, 1, 0, "PASS")
	b.StrategySummary = "revision"
	before := b.CanonicalDigest()
	r1 := f.review(t, b, 1, 1, "PASS")
	b.CriticReviewSHA256 = r1
	if b.CanonicalDigest() != before {
		t.Fatal("cyclic review projection")
	}
	f.publishPlan(t, b)
	must(t, CommitGeneration(f.root, f.auth, f.g))
	p, err := VerifyProvenance(f.root, f.auth.Policy)
	must(t, err)
	want := map[string]string{"04_proof/critic_reviews/1_l01_r0.json": r0, "04_proof/critic_reviews/1_l01_r1.json": r1}
	if p.CriticReviewsSHA256 != canonicalDigest(want) {
		t.Fatal("wrong manifest", p.CriticReviewsSHA256)
	}
	exhausted := b
	exhausted.BranchID, exhausted.CriticReviewSHA256, exhausted.LineageExhausted, exhausted.ExhaustedPriorCriticSHA256 = "b02", "", true, r1
	split := exhausted
	split.LineageExhausted, split.ExhaustedPriorCriticSHA256, split.SplitParentCriticSHA256 = false, "", r1
	split.Nodes = append([]BlueprintNode(nil), b.Nodes...)
	split.Nodes[0].TacticFamily = "derived"
	for _, valid := range []BlueprintBranch{b, exhausted, split} {
		f.publishPlan(t, valid)
		_, err := VerifyProvenance(f.root, f.auth.Policy)
		must(t, err)
	}
	for _, tc := range []struct {
		start  BlueprintBranch
		change func(*BlueprintBranch)
	}{
		{b, func(b *BlueprintBranch) { b.CriticReviewSHA256 = "" }},
		{b, func(b *BlueprintBranch) { b.StrategySummary += "!" }},
		{b, func(b *BlueprintBranch) { b.SplitParentCriticSHA256 = r0 }},
		{b, func(b *BlueprintBranch) { b.LineageExhausted = true }},
		{exhausted, func(b *BlueprintBranch) { b.ExhaustedPriorCriticSHA256 = r0 }},
		{exhausted, func(b *BlueprintBranch) { b.LineageExhausted = false }},
		{exhausted, func(b *BlueprintBranch) { b.LineageID = "l02" }},
		{split, func(b *BlueprintBranch) { b.LineageID = "l02" }},
		{split, func(b *BlueprintBranch) { b.SplitParentCriticSHA256 = digest(nil) }},
		{split, func(b *BlueprintBranch) { b.SplitParentCriticSHA256 = r0 }},
		{split, func(b *BlueprintBranch) { b.SplitParentCriticSHA256 = ""; b.CriticReviewSHA256 = r1 }},
	} {
		bad := tc.start
		tc.change(&bad)
		f.publishPlan(t, bad)
		if _, err := VerifyProvenance(f.root, f.auth.Policy); err == nil {
			t.Fatal("invalid review snapshot", bad)
		}
	}
	must(t, os.Remove(filepath.Join(f.root, proofDir, planName)))
	if _, err := VerifyProvenance(f.root, f.auth.Policy); err == nil {
		t.Fatal("removed entire reviewed plan")
	}
	f.publishPlan(t, BlueprintBranch{BranchID: "fast_pass", Nodes: b.Nodes})
	if _, err := VerifyProvenance(f.root, f.auth.Policy); err == nil {
		t.Fatal("replaced reviewed plan with fast pass")
	}
	f.publishPlan(t, b)
	must(t, os.Remove(filepath.Join(f.root, proofDir, criticDir, "1_l01_r0.json")))
	_, err = VerifyRunLedger(f.root, f.auth.Policy, "run")
	must(t, err)
	if _, err := VerifyProvenance(f.root, f.auth.Policy); err == nil {
		t.Fatal("missing review replayed")
	}
}

func TestCommittedCriticSnapshotEpochs(t *testing.T) {
	for _, binding := range []string{"exhausted", "split"} {
		for _, tc := range []struct {
			name, status, nextLineage string
			valid                     bool
		}{
			{"interrupted", "interrupted", "", true},
			{"stopped", "budget_exhausted", "", true},
			{"other-lineage", "interrupted", "l02", true},
			{"superseded", "interrupted", "l01", false},
			{"proved", "proved", "", false},
		} {
			t.Run(binding+"/"+tc.name, func(t *testing.T) {
				f := newPortfolioFixture(t)
				b := criticBranch()
				f.review(t, b, 1, 0, "REVISE_SKETCH")
				r1 := f.review(t, b, 1, 1, "CONDITION_DEFECT")
				b.BranchID = "b02"
				if binding == "exhausted" {
					b.LineageExhausted, b.ExhaustedPriorCriticSHA256 = true, r1
				} else {
					b.SplitParentCriticSHA256 = r1
				}
				f.publishPlan(t, b)
				f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 2, Role: "blueprint_portfolio"})
				if tc.nextLineage != "" {
					next := criticBranch()
					next.LineageID = tc.nextLineage
					f.review(t, next, 2, 0, "PASS")
				}
				var err error
				if tc.status == "proved" {
					var meta generationMeta
					must(t, novelty.Decode(f.g.RunMeta, &meta))
					meta.WavesUsed = 2
					f.g.RunMeta = canonical(t, meta)
					f.g.GuardState = canonical(t, generationGuard{WavesCompleted: 2, Status: "proved"})
					err = CommitGeneration(f.root, f.auth, f.g)
				} else {
					err = f.stop(t, tc.status, 2, nil)
				}
				if !tc.valid {
					requireUnboundBranch(t, err)
					return
				}
				must(t, err)
				_, err = VerifyProvenance(f.root, f.auth.Policy)
				must(t, err)
			})
		}
	}
}

func TestV1NoV2MembersOrArtifacts(t *testing.T) {
	for _, name := range []string{criticDir, leafAuditDir, egressName} {
		f := newPortfolioFixture(t)
		f.g.Provenance.SchemaVersion = ProofProvenanceSchemaV1
		must(t, CommitGeneration(f.root, f.auth, f.g))
		p, err := VerifyProvenance(f.root, f.auth.Policy)
		must(t, err)
		for _, field := range []string{`"open_prover_models":[]`, `"inherited_open_prover_models":[]`, `"critic_reviews_sha256":""`, `"colab_egress_sha256":""`} {
			raw := canonical(t, p)
			bad := append([]byte("{"+field+","), raw[1:]...)
			if Decode(bad, &ProofProvenance{}) == nil {
				t.Fatal("accepted", field)
			}
			env := readTest(t, filepath.Join(f.root, proofDir, provenanceName))
			if Decode(bytes.Replace(env, raw, bad, 1), &ProofEnvelope{}) == nil {
				t.Fatal("envelope accepted", field)
			}
		}
		path := filepath.Join(f.root, proofDir, name)
		if name == egressName {
			writeTest(t, path, nil)
		} else {
			must(t, os.Mkdir(path, 0700))
		}
		if _, err := VerifyProvenance(f.root, f.auth.Policy); err == nil {
			t.Fatal("v1 accepted", name)
		}
	}
}

func TestProvenanceBindings(t *testing.T) {
	auth := testAuthority(t)
	root := prepareRun(t, auth)
	must(t, CommitGeneration(root, auth, testGeneration(t, 1)))
	for _, path := range []string{proofDir + "/Solution/Main.lean", proofDir + "/" + metaName, proofDir + "/" + guardName, proofDir + "/" + graphName, proofDir + "/" + simplifyName, proofDir + "/" + provenanceName, proofDir + "/" + obstructionsName, proofDir + "/" + falsifyName, proofDir + "/lemma_vault/index.json", "05_verify/" + auditName} {
		file := filepath.Join(root, path)
		raw := readTest(t, file)
		// Nonsemantic changes still alter the bound byte identity. Envelopes
		// themselves are authenticated canonically, so corrupt their signature.
		changed := append(bytes.Clone(raw), ' ')
		if filepath.Base(path) == provenanceName {
			var env ProofEnvelope
			must(t, novelty.Decode(raw, &env))
			env.Signature[0] ^= 1
			changed = canonical(t, env)
		}
		writeTest(t, file, changed)
		if _, err := VerifyProvenance(root, auth.Policy); err == nil {
			t.Fatal("unbound", path)
		}
		writeTest(t, file, raw)
	}
	_, err := VerifyProvenance(root, auth.Policy)
	must(t, err)
}
