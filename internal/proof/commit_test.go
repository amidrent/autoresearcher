package proof

import (
	"bytes"
	"errors"
	"fmt"
	"maps"
	"os"
	"path/filepath"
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
