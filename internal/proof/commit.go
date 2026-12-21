package proof

import (
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"slices"
	"syscall"

	"autoresearcher/internal/novelty"
)

const (
	mutationLock   = ".run_mutation.lock"
	journalName    = ".commit_journal.json"
	prevDir        = ".commit_prev"
	stagedDir      = ".commit_staged"
	prevManifest   = "prev_manifest.json"
	stagedManifest = "staged_manifest.json"
)

var ErrRecoveryRequired = errors.New("incomplete generation: exclusive recovery required")

// RunMutation is also the capability used by callers holding a lock across
// admission, one-shot reservation and publication. Never reacquire a flock on
// a second file description from inside a locked transaction.
type RunMutation struct {
	root, stage *PinnedDir
	lock        *os.File
	exclusive   bool
}

func (m *RunMutation) Close() error {
	var err error
	if m.lock != nil {
		err = m.lock.Close()
	}
	return errors.Join(err, m.stage.Close(), m.root.Close())
}

func AcquireRunMutationExclusive(runRoot string) (*RunMutation, error) {
	return acquireMutation(runRoot, true)
}
func AcquireRunMutationShared(runRoot string) (*RunMutation, error) {
	return acquireMutation(runRoot, false)
}

// AcquireRunMutationReadOnly is the export lease. Unlike an ordinary first
// reader it must never create a lock, even in a writable sealed archive.
// A provenance file only permits the lockless path; the caller still has to
// authenticate the generation and the complete downstream evidence.
func AcquireRunMutationReadOnly(runRoot string) (*RunMutation, error) {
	root, err := PinDir(runRoot)
	if err != nil {
		return nil, err
	}
	stage, err := root.subdir(proofDir, false)
	if err != nil {
		root.Close()
		return nil, err
	}
	m := &RunMutation{root: root, stage: stage}
	m.lock, err = lockFile(stage, mutationLock, os.O_RDONLY, syscall.LOCK_SH)
	if errors.Is(err, fs.ErrNotExist) {
		seal, sealErr := stage.root.Lstat(provenanceName)
		dir, statErr := stage.dir.Stat()
		// Immutable mounts can retain writable mode bits. Probe W_OK on
		// the held descriptor, never by attempting to create a file.
		const writeOK = 2
		readOnly := statErr == nil && (dir.Mode().Perm()&0222 == 0 ||
			errors.Is(syscall.Faccessat(int(stage.dir.Fd()), ".", writeOK, 0), syscall.EROFS))
		if sealErr == nil && regular(seal) || errors.Is(sealErr, fs.ErrNotExist) && readOnly {
			err = nil
		} else {
			err = fmt.Errorf("unsealed lockless proof: %w", ErrUnsafePath)
		}
	}
	if err == nil {
		err = m.check(false)
	}
	if err != nil {
		m.Close()
		return nil, err
	}
	return m, nil
}

func acquireMutation(runRoot string, exclusive bool) (*RunMutation, error) {
	root, err := PinDir(runRoot)
	if err != nil {
		return nil, err
	}
	stage, err := root.subdir(proofDir, exclusive)
	if err != nil {
		root.Close()
		return nil, err
	}
	m := &RunMutation{root: root, stage: stage, exclusive: exclusive}
	flags, how := os.O_RDONLY, syscall.LOCK_SH
	if exclusive {
		flags, how = os.O_RDWR|os.O_CREATE, syscall.LOCK_EX
	}
	m.lock, err = lockFile(stage, mutationLock, flags, how)
	if !exclusive && errors.Is(err, fs.ErrNotExist) {
		// Immutable archives may predate the lock. Only a missing entry can
		// use this path; never ignore a present malformed or inaccessible lock.
		st, statErr := stage.dir.Stat()
		if statErr == nil && st.Mode().Perm()&0222 == 0 {
			err = nil
		} else {
			m.lock, err = lockFile(stage, mutationLock, os.O_RDONLY|os.O_CREATE, how)
			if errors.Is(err, syscall.EROFS) {
				err = nil
			}
		}
	}
	if err == nil && !exclusive {
		err = m.check(false)
	}
	if err != nil {
		m.Close()
		return nil, err
	}
	return m, nil
}

func (m *RunMutation) identity() error {
	if err := m.root.Verify(); err != nil {
		return err
	}
	if m.lock == nil {
		return m.stage.Verify()
	}
	return m.stage.checkFile(m.lock, mutationLock)
}
func (m *RunMutation) check(write bool) error {
	if write && !m.exclusive {
		return fs.ErrPermission
	}
	if err := m.identity(); err != nil {
		return err
	}
	_, err := m.stage.root.Lstat(journalName)
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	if err != nil {
		return err
	}
	return ErrRecoveryRequired
}

type commitJournal struct {
	Phase                string `json:"phase"`
	HasPrevGeneration    bool   `json:"has_prev_generation"`
	PrevManifestSHA256   string `json:"prev_manifest_sha256"`
	StagedManifestSHA256 string `json:"staged_manifest_sha256"`
}

func (m *RunMutation) journal(j commitJournal) error {
	raw, err := novelty.Canonical(j)
	if err != nil {
		return err
	}
	if err = m.identity(); err != nil {
		return err
	}
	return m.stage.WriteAtomic(journalName, raw)
}

// renamePinned moves one verified entry between two held parent descriptors.
// Both parents must be durable before proceeding to the next journal step.
func renamePinned(from, to *PinnedDir, name string, directory bool) error {
	if err := from.Verify(); err != nil {
		return err
	}
	if err := to.Verify(); err != nil {
		return err
	}
	before, err := from.root.Lstat(name)
	if err != nil {
		return err
	}
	if directory && (!before.IsDir() || !owned(before)) || !directory && !regular(before) {
		return ErrUnsafePath
	}
	prior, err := to.root.Lstat(name)
	if err == nil && (directory || !regular(prior)) {
		return ErrUnsafePath
	}
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	if err = syscall.Renameat(int(from.dir.Fd()), name, int(to.dir.Fd()), name); err != nil {
		return err
	}
	after, err := to.root.Lstat(name)
	if err != nil || !os.SameFile(before, after) {
		return ErrUnsafePath
	}
	return errors.Join(to.dir.Sync(), from.dir.Sync(), from.Verify(), to.Verify())
}

func (m *RunMutation) clearDirs(names ...string) error {
	if err := m.identity(); err != nil {
		return err
	}
	for _, name := range names {
		st, err := m.stage.root.Lstat(name)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil {
			return err
		}
		if !st.IsDir() || !owned(st) {
			return ErrUnsafePath
		}
		if err = m.stage.root.RemoveAll(name); err != nil {
			return err
		}
	}
	return m.stage.dir.Sync()
}

func (m *RunMutation) finish(committed bool) error {
	// Committed recovery needs no backup. Rollback must keep its complete
	// snapshot until the restored live files and ledger are durable and the
	// prepared journal has been durably unlinked. Both orders are reentrant.
	if committed {
		if err := m.clearDirs(prevDir, stagedDir, ".simplify_work"); err != nil {
			return err
		}
	} else if err := m.clearDirs(".simplify_work"); err != nil {
		return err
	}
	if err := m.stage.root.Remove(journalName); err != nil {
		return err
	}
	if err := m.stage.dir.Sync(); err != nil {
		return err
	}
	if !committed {
		return m.clearDirs(prevDir, stagedDir)
	}
	return nil
}

// CommitGeneration is the single-call form. Call the method instead when the
// caller already owns the exclusive run lock.
func CommitGeneration(runRoot string, auth Authority, g Generation) error {
	m, err := AcquireRunMutationExclusive(runRoot)
	if err != nil {
		return err
	}
	defer m.Close()
	return m.CommitGeneration(auth, g)
}
func (m *RunMutation) CommitGeneration(auth Authority, g Generation) error {
	return m.commit(auth, g, func(string) error { return nil })
}

// stop is a package-private crash-injection seam at durable boundaries only.
func (m *RunMutation) commit(auth Authority, g Generation, stop func(string) error) error {
	if err := m.check(true); err != nil {
		return err
	}
	if err := m.clearDirs(prevDir, stagedDir); err != nil {
		return err
	}
	// Seal precisely the tip that is current at publication, even if an
	// unrelated goroutine attempts a log append during the swap.
	ledger, err := lockFile(m.stage, ledgerName, os.O_RDONLY, syscall.LOCK_SH)
	if err != nil {
		return err
	}
	defer ledger.Close()
	old, hasPrev, err := m.liveFiles()
	if err != nil {
		return err
	}
	next, err := g.files()
	if err != nil {
		return err
	}
	if err = m.validateTransition(auth, old, next, hasPrev, g.Provenance); err != nil {
		return err
	}
	prev, err := m.stage.subdir(prevDir, true)
	if err != nil {
		return err
	}
	defer prev.Close()
	staged, err := m.stage.subdir(stagedDir, true)
	if err != nil {
		return err
	}
	defer staged.Close()
	j := commitJournal{Phase: "prepared", HasPrevGeneration: hasPrev}
	if j.PrevManifestSHA256, err = old.writeSnapshot(prev, prevManifest, false); err != nil {
		return err
	}
	if err = stop("snapshot"); err != nil {
		return err
	}
	if j.StagedManifestSHA256, err = next.writeSnapshot(staged, stagedManifest, true); err != nil {
		return err
	}
	if err = stop("staged"); err != nil {
		return err
	}
	if err = m.journal(j); err != nil {
		return err
	}
	if err = stop("prepared"); err != nil {
		return err
	}
	if err = m.swap(prev, staged, hasPrev, stop); err != nil {
		return err
	}
	if err = m.stage.checkFile(ledger, ledgerName); err != nil {
		return err
	}
	live, ok, err := m.liveFiles()
	if err != nil || !ok || !maps.Equal(live.manifest(), next.manifest()) {
		return fmt.Errorf("%w: changed during commit", ErrInvalid)
	}
	if _, err = m.verifyFiles(auth.Policy, live); err != nil {
		return err
	}
	j.Phase = "committed"
	if err = m.journal(j); err != nil {
		return err
	}
	if err = stop("committed"); err != nil {
		return err
	}
	return m.finish(true)
}

func (m *RunMutation) swap(prev, staged *PinnedDir, hasPrev bool, stop func(string) error) error {
	if hasPrev {
		if err := renamePinned(m.stage, prev, "Solution", true); err != nil {
			return err
		}
		if err := stop("old_solution"); err != nil {
			return err
		}
	}
	if err := renamePinned(staged, m.stage, "Solution", true); err != nil {
		return err
	}
	if err := stop("new_solution"); err != nil {
		return err
	}
	verify, err := m.root.subdir("05_verify", true)
	if err != nil {
		return err
	}
	defer verify.Close()
	for _, name := range generationNames {
		target := m.stage
		if name == auditName {
			target = verify
		}
		if err = renamePinned(staged, target, name, false); err != nil {
			return err
		}
		if err = stop(name); err != nil {
			return err
		}
	}
	return nil
}

func readManifest(d *PinnedDir, name, want string) (map[string]string, error) {
	raw, err := d.ReadFile(name, maxArtifact)
	var manifest map[string]string
	if err != nil || digest(raw) != want || novelty.Decode(raw, &manifest) != nil || manifest == nil {
		return nil, fmt.Errorf("%w: commit manifest", ErrInvalid)
	}
	for file, h := range manifest {
		if !hashes(h) || !slices.Contains(generationNames, file) && !solutionFile(file) {
			return nil, ErrUnsafePath
		}
	}
	return manifest, nil
}

// The old Solution either has not moved yet, is parked in .commit_prev, or
// has already been restored by another interrupted recovery. Check its actual
// bytes against the previous manifest before modifying anything.
func (m *RunMutation) previous(prev *PinnedDir, j commitJournal) (generationFiles, bool, error) {
	manifest, err := readManifest(prev, prevManifest, j.PrevManifestSHA256)
	if err != nil {
		return nil, false, err
	}
	files := generationFiles{}
	for _, name := range generationNames {
		if _, ok := manifest[name]; !ok {
			continue
		}
		files[name], err = prev.ReadFile(name, maxArtifact)
		if err != nil {
			return nil, false, err
		}
	}
	parked := false
	if j.HasPrevGeneration {
		sol, err := prev.subdir("Solution", false)
		parked = err == nil
		if errors.Is(err, fs.ErrNotExist) {
			sol, err = m.stage.subdir("Solution", false)
		}
		if err != nil {
			return nil, false, err
		}
		defer sol.Close()
		if err = collectSolution(sol, "Solution/", files); err != nil {
			return nil, false, err
		}
	}
	if !maps.Equal(files.manifest(), manifest) || j.HasPrevGeneration != (files[provenanceName] != nil) {
		return nil, false, fmt.Errorf("%w: previous generation checksum", ErrInvalid)
	}
	return files, parked, nil
}

func (m *RunMutation) undoSolution(prev, staged *PinnedDir, next map[string]string, parked bool) error {
	sol, err := m.stage.subdir("Solution", false)
	if err == nil {
		defer sol.Close()
		files := generationFiles{}
		if err = collectSolution(sol, "Solution/", files); err != nil {
			return err
		}
		want := maps.Clone(next)
		for _, name := range generationNames {
			delete(want, name)
		}
		if !maps.Equal(files.manifest(), want) {
			return fmt.Errorf("%w: unexpected live solution", ErrInvalid)
		}
		if err = renamePinned(m.stage, staged, "Solution", true); err != nil {
			return err
		}
	} else if !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	if parked {
		return renamePinned(prev, m.stage, "Solution", true)
	}
	return nil
}

func (m *RunMutation) restoreFiles(old generationFiles, next map[string]string) error {
	for _, name := range generationNames {
		d, path := m.livePath(name)
		if raw, ok := old[name]; ok {
			if err := d.WriteAtomic(path, raw); err != nil {
				return err
			}
			continue
		}
		// First-ever promotion: delete only a known partial new file, never
		// a preexisting live checkpoint or unrelated run evidence.
		raw, err := d.ReadFile(path, maxArtifact)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil || digest(raw) != next[name] {
			return ErrUnsafePath
		}
		parent, base, err := d.parent(path, false)
		if err != nil {
			return err
		}
		err = errors.Join(parent.root.Remove(base), parent.dir.Sync(), parent.Close())
		if err != nil {
			return err
		}
	}
	return nil
}

func (m *RunMutation) recordRollback(auth Authority, p ProofProvenance) error {
	entries, err := readLedger(m.stage, auth.Policy, p.RunID)
	if err != nil {
		return err
	}
	last := entries[len(entries)-1]
	if last.Seq > p.LedgerHeadSeq && last.Event == "simplify_rollback" {
		return nil
	}
	_, err = appendLedger(m.stage, auth, RunLedgerEntry{RunID: p.RunID, Event: "simplify_rollback"})
	return err
}

func (m *RunMutation) rollback(auth Authority, j commitJournal) error {
	prev, err := m.stage.subdir(prevDir, false)
	if err != nil {
		return err
	}
	defer prev.Close()
	staged, err := m.stage.subdir(stagedDir, false)
	if err != nil {
		return err
	}
	defer staged.Close()
	next, err := readManifest(staged, stagedManifest, j.StagedManifestSHA256)
	if err != nil {
		return err
	}
	old, parked, err := m.previous(prev, j)
	if err != nil {
		return err
	}
	if j.HasPrevGeneration {
		if _, err = m.verifyFiles(auth.Policy, old); err != nil {
			return err
		}
	}
	if parked || !j.HasPrevGeneration {
		if err = m.undoSolution(prev, staged, next, parked); err != nil {
			return err
		}
	}
	if err = m.restoreFiles(old, next); err != nil {
		return err
	}
	if j.HasPrevGeneration {
		live, _, err := m.liveFiles()
		if err != nil {
			return err
		}
		p, err := m.verifyFiles(auth.Policy, live)
		if err != nil {
			return err
		}
		if err = m.recordRollback(auth, p); err != nil {
			return err
		}
	}
	return m.finish(false)
}

// RecoverCommit uses an external signing authority for the rollback record;
// no private key path or policy may come from the journal or the run.
func RecoverCommit(runRoot string, auth Authority) error {
	m, err := AcquireRunMutationExclusive(runRoot)
	if err != nil {
		return err
	}
	defer m.Close()
	return m.RecoverCommit(auth)
}
func (m *RunMutation) RecoverCommit(auth Authority) error {
	if !m.exclusive {
		return fs.ErrPermission
	}
	if err := m.identity(); err != nil {
		return err
	}
	raw, err := m.stage.ReadFile(journalName, maxArtifact)
	if errors.Is(err, fs.ErrNotExist) {
		return m.clearDirs(prevDir, stagedDir)
	}
	if err != nil {
		return err
	}
	var j commitJournal
	if novelty.Decode(raw, &j) != nil || !hashes(j.PrevManifestSHA256, j.StagedManifestSHA256) {
		return ErrInvalid
	}
	switch j.Phase {
	case "prepared":
		return m.rollback(auth, j)
	case "committed":
		live, _, err := m.liveFiles()
		if err != nil {
			return err
		}
		if _, err = m.verifyFiles(auth.Policy, live); err != nil {
			return err
		}
		return m.finish(true)
	default:
		return ErrInvalid
	}
}
