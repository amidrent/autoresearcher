package pipeline

import (
	"context"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/explorer"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
	"autoresearcher/internal/version"
)

// ImportOptions deliberately has no family, authority, archive or verifier override.
type ImportOptions struct {
	RunDir, SourceRunDir, TrustDir, LegacyAttestation, LeanRoot string
}

type importSource struct {
	runID, prover, provenanceHash, auditHash string
	families                                 []string
	files                                    map[string][]byte
	trace                                    []byte
	sourceProvenance                         string
	openProver                               []proof.OpenProverAttribution
}

// The legacy solution commitment is SHA-256 of the canonical JSON object
// {"Solution/<module>.lean": "<sha256 of exact bytes>", ...}. No dependence
// on filesystem order, mtimes, receipt presentation or the source root.
func solutionDigest(files map[string][]byte) (string, error) {
	manifest := make(map[string]string, len(files))
	for name, data := range files {
		manifest[name] = digest(data)
	}
	data, err := novelty.Canonical(manifest)
	return digest(data), err
}

// Snapshot the actual tree, not a list supplied by an importing caller. A
// signature over an audit can authorize exactly its inventory, in both directions.
func snapshotImport(root *os.Root, pin *proof.PinnedDir, audit verifier.Receipt) (map[string][]byte, error) {
	if audit.Status != "verified" || audit.Outcome != "" || len(audit.SolutionFiles) == 0 || len(audit.SolutionFiles) >= 256 {
		return nil, errors.New("invalid source audit")
	}
	expected := make(map[string]string, len(audit.SolutionFiles))
	for _, f := range audit.SolutionFiles {
		expected[f.Path] = f.SHA256
	}
	files := map[string][]byte{}
	remaining := 64 << 20
	err := fs.WalkDir(root.FS(), solutionDir, func(name string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if strings.HasPrefix(d.Name(), ".") || d.Type()&fs.ModeSymlink != 0 {
			return errUnsafe
		}
		if d.IsDir() {
			return nil
		}
		path := strings.TrimPrefix(name, proofDir+"/")
		if !d.Type().IsRegular() || !strings.HasSuffix(path, ".lean") || expected[path] == "" {
			return errUnsafe
		}
		data, err := pin.ReadFile(name, int64(min(remaining, maxSource)))
		if err != nil || len(data) == 0 || digest(data) != expected[path] {
			return errors.New("source solution hash mismatch")
		}
		remaining -= len(data)
		files[path] = data
		return nil
	})
	if err != nil || len(files) != len(audit.SolutionFiles) {
		return nil, errors.New("missing, extra or changed source Solution files")
	}
	return files, pin.Verify()
}

func readLegacy(pin *proof.PinnedDir, external string) ([]byte, error) {
	if external == "" {
		return pin.ReadFile(legacyPath, maxDocument)
	}
	parent, err := proof.PinDir(filepath.Dir(external))
	if err != nil {
		return nil, err
	}
	defer parent.Close()
	return parent.ReadFile(filepath.Base(external), maxDocument)
}

func (s *importSource) legacy(root *os.Root, pin *proof.PinnedDir, policy novelty.Policy, challenge, external string) error {
	// A damaged or stripped v4 run is not a historical run. In particular,
	// never fall through here on a failed signature or authoritative:false.
	for _, name := range []string{provenancePath, proofDir + "/run_ledger.jsonl", proofDir + "/simplify_state.json", tracePath,
		proofDir + "/critic_reviews", proofDir + "/leaf_audits", proofDir + "/colab_egress.jsonl"} {
		if present(root, name) {
			return errors.New("v4 evidence cannot be authenticated as legacy")
		}
	}
	raw, err := readLegacy(pin, external)
	var env proof.LegacyEnvelope
	if err != nil || proof.Decode(raw, &env) != nil || env.Verify(policy) != nil {
		return errors.New("owner-signed legacy run attestation required")
	}
	a := env.Attestation
	meta, err := pin.ReadFile(metaPath, maxDocument)
	var m RunMeta
	if err != nil || novelty.Decode(meta, &m) != nil || digest(meta) != a.RunMetaSHA256 || m.Status != proved || m.ProverFamily != a.SourceProverFamily ||
		m.Stage4Mode != "" || m.StrategistFamily != "" || m.ContributingFamilies != nil || m.SimplifyOutcome != "" {
		return errors.New("legacy run metadata mismatch")
	}
	guard, err := pin.ReadFile(guardPath, maxDocument)
	if err != nil || digest(guard) != a.GuardStateSHA256 || a.ChallengeSHA256 != challenge || a.RunID != s.runID || a.AuditReceiptSHA256 != s.auditHash {
		return errors.New("legacy source identity mismatch")
	}
	hash, err := solutionDigest(s.files)
	if err != nil || hash != a.SourceSolutionSHA256 {
		return errors.New("legacy solution commitment mismatch")
	}
	s.prover, s.families, s.provenanceHash = a.SourceProverFamily, a.SourceContributingFamilies, digest(raw)
	return nil
}

func (s *importSource) signed(root *os.Root, pin *proof.PinnedDir, policy novelty.Policy, challenge string) error {
	// The source is read-only. Don't let the shared-reader helper create a
	// missing permanent lock in a mutable, partially stripped source.
	if !present(root, proofDir+"/.run_mutation.lock") {
		if st, err := root.Lstat(proofDir); err != nil || st.Mode().Perm()&0222 != 0 {
			return errors.New("missing v4 source generation lock")
		}
	}
	p, err := proof.VerifyProvenance(root.Name(), policy)
	if err != nil || !p.Authoritative || p.Status != proved || p.RunID != s.runID || p.ChallengeSHA256 != challenge || p.AuditReceiptSHA256 != s.auditHash {
		return errors.New("authoritative, verified source provenance required")
	}
	raw, err := pin.ReadFile(provenancePath, maxDocument)
	var env proof.ProofEnvelope
	if err != nil || proof.Decode(raw, &env) != nil || env.Verify(policy) != nil || !reflect.DeepEqual(env.Provenance, p) {
		return errors.New("changed source proof provenance")
	}
	if p.CitationsTraceSHA256 != "" {
		s.trace, err = pin.ReadFile(tracePath, maxDocument)
		if err != nil || digest(s.trace) != p.CitationsTraceSHA256 {
			return errors.New("changed source citation trace")
		}
	}
	if p.SchemaVersion == proof.ProofProvenanceSchema {
		// Replay must be independent of the source directory's lifetime. Pin
		// the exact authenticated envelope, not a caller-provided summary.
		s.sourceProvenance = string(raw)
		s.openProver = p.SourceOpenProverModels()
	}
	s.prover, s.families, s.provenanceHash = p.ProverFamily, p.ContributingFamilies, digest(raw)
	return nil
}

func authenticateSource(root *os.Root, policy novelty.Policy, challenge, external string) (importSource, error) {
	var s importSource
	pin, err := proof.PinDir(root.Name())
	if err != nil {
		return s, err
	}
	defer pin.Close()
	data, err := pin.ReadFile(admission.ChallengePath, maxSource)
	if err != nil || digest(data) != challenge {
		return s, errors.New("source Challenge differs from admitted destination")
	}
	// Historical intake schemas may differ. Only identify the run here;
	// authority always comes from a signed envelope under the destination policy.
	var id struct {
		RunID string `json:"run_id"`
	}
	problem, err := pin.ReadFile(admission.ProblemPath, maxDocument)
	if err != nil || json.Unmarshal(problem, &id) != nil || id.RunID == "" {
		return s, errors.New("missing source run identity")
	}
	s.runID = id.RunID
	data, err = pin.ReadFile(auditPath, maxDocument)
	var audit verifier.Receipt
	if err != nil || novelty.Decode(data, &audit) != nil || audit.ChallengeSHA256 != challenge {
		return s, errors.New("unbound source audit receipt")
	}
	s.auditHash = digest(data)
	if s.files, err = snapshotImport(root, pin, audit); err != nil {
		return s, err
	}
	if present(root, provenancePath) {
		err = s.signed(root, pin, policy, challenge)
	} else {
		err = s.legacy(root, pin, policy, challenge, external)
	}
	return s, errors.Join(err, pin.Verify())
}

func importGraph(files map[string][]byte, target string) (proof.ProofGraph, error) {
	g := proof.ProofGraph{SchemaVersion: proof.ProofGraphSchema, GraphVersion: 1, CheckpointEvent: "proof_import", Phase: "verified"}
	decls, err := paper.SolutionDeclarations(files)
	if err != nil {
		return g, err
	}
	now := time.Now().UTC().Format(time.RFC3339Nano)
	found := false
	for _, d := range decls {
		deps := make([]string, len(d.Dependencies))
		for i, key := range d.Dependencies {
			deps[i] = "lean:" + key
		}
		found = found || d.Name == target
		g.Nodes = append(g.Nodes, proof.ProofNode{
			LeanNode:     proof.LeanNode{ID: "lean:" + d.SolutionKey(), Name: d.Name, Kind: d.Kind, File: d.File, Start: d.LineStart, End: d.LineEnd, Deps: deps},
			NodeRevision: 1, LeanStatementSHA256: digest([]byte(d.Signature)), LeanDeclID: d.Name, Status: "verified", Critical: d.Name == target,
			LiveSourcePath: proofDir + "/" + d.File, SourceSHA256: digest(files[d.File]), ObstructionIDs: []string{}, UpdatedUTC: now,
		})
	}
	if !found {
		return g, errors.New("verified target missing from import graph")
	}
	return g, g.Validate()
}

func (r *run) cleanImport() error {
	if present(r.root, "06_paper") || present(r.root, "07_referee") {
		return errors.New("proof-import cannot replace manuscript evidence")
	}
	for _, name := range []string{proofDir, verifyDir} {
		if err := checkDir(r.root, name); errors.Is(err, fs.ErrNotExist) {
			continue
		} else if err != nil {
			return err
		}
		entries, err := fs.ReadDir(r.root.FS(), name)
		if err != nil {
			return err
		}
		for _, e := range entries {
			if name != proofDir || e.Name() != ".run_mutation.lock" || !e.Type().IsRegular() {
				return fmt.Errorf("proof-import requires clean %s", name)
			}
		}
	}
	return nil
}

func (r *run) importAdmission(ctx context.Context) error {
	if err := r.liveAdmission(ctx); err != nil {
		return err
	}
	var receipt admission.Receipt
	if err := decode(r.root, admission.ReceiptPath, &receipt); err != nil {
		return err
	}
	at, err := time.Parse(time.RFC3339, receipt.ExecutedAt)
	if age := time.Since(at); err != nil || age >= 24*time.Hour || age < -time.Duration(r.policy.Skew)*time.Second {
		return errors.New("proof-import requires fresh live falsification")
	}
	return r.cleanImport()
}

func (r *run) verifyImport(ctx context.Context, lean string, source importSource, verify verifyFunc, budget *proof.Budget, recheck func() error) (verifier.Receipt, error) {
	var rec verifier.Receipt
	err := scratch(func(dir string) error {
		d, err := proof.PinDir(dir)
		if err != nil {
			return err
		}
		defer d.Close()
		for name, data := range source.files {
			if err := d.WriteAtomic(name, data); err != nil {
				return err
			}
		}
		if err := d.WriteAtomic("Challenge.lean", r.challenge); err != nil {
			return err
		}
		opts := r.verifierOptions(lean)
		opts.SolutionPath, opts.Timeout = filepath.Join(dir, "Solution"), proof.Tier1Reserve
		permit, err := budget.AcquireBatch(ctx)
		if err != nil {
			return err
		}
		defer permit.Close()
		// A slot wait can outlast the live admission or a policy generation.
		if err := recheck(); err != nil {
			return err
		}
		rec, err = verify(ctx, opts)
		if err != nil {
			return err
		}
		if err := errors.Join(ctx.Err(), d.Verify()); err != nil {
			return err
		}
		if !r.bound(rec) || rec.Status != "verified" || !rec.SandboxEnforced || !rec.ComparatorPass || !rec.LeancheckerPass || len(rec.SolutionFiles) != len(source.files) {
			return errors.New("unbound or unsuccessful import verification")
		}
		for _, file := range rec.SolutionFiles {
			if len(source.files[file.Path]) == 0 || digest(source.files[file.Path]) != file.SHA256 {
				return errors.New("verifier inventory differs from authenticated source")
			}
		}
		// Apply the same independent Stage 5 inventory and receipt replay to
		// the frozen scratch tree, before creating any generation evidence.
		replay := rec
		replay.ChallengePath = "Challenge.lean"
		raw, err := novelty.Canonical(replay)
		if err != nil {
			return err
		}
		root, err := os.OpenRoot(dir)
		if err != nil {
			return err
		}
		defer root.Close()
		_, _, err = explorer.ReadVerifiedProof(root, raw)
		return err
	})
	return rec, err
}

func generationFor(meta RunMeta, guard GuardState, graph proof.ProofGraph, files map[string][]byte, audit []byte, runID, challenge string) (proof.Generation, error) {
	return generationForWithOpenProver(meta, guard, graph, files, audit, runID, challenge, nil, nil)
}

func generationForWithOpenProver(meta RunMeta, guard GuardState, graph proof.ProofGraph, files map[string][]byte, audit []byte, runID, challenge string, openProver, inheritedOpenProver []proof.OpenProverAttribution) (proof.Generation, error) {
	g := proof.Generation{Solution: files, AuditReceipt: audit, Provenance: proof.ProofProvenance{
		SchemaVersion: proof.ProofProvenanceSchema, EngineVersion: version.BaseVersion(), RunID: runID, ChallengeSHA256: challenge,
		ProverFamily: meta.ProverFamily, StrategistFamily: meta.StrategistFamily, ContributingFamilies: meta.ContributingFamilies,
		Stage4Mode: meta.Stage4Mode, Status: meta.Status, Authoritative: true,
		OpenProverModels: openProver, InheritedOpenProverModels: inheritedOpenProver,
	}}
	for dst, v := range map[*[]byte]any{
		&g.RunMeta: meta, &g.GuardState: guard, &g.ProofGraph: graph,
		&g.SimplifyState:   proof.SimplifyState{SchemaVersion: proof.SimplifyStateSchema, Status: "pending"},
		&g.SimplifyReceipt: proof.SimplifyReceipt{SchemaVersion: proof.SimplifyReceiptSchema, Outcome: "pending", FindingsApplied: []string{}, BaselineAuditSHA256: digest(audit)},
	} {
		b, err := novelty.Canonical(v)
		if err != nil {
			return g, err
		}
		*dst = b
	}
	return g, nil
}

// An import has no worker role or tab. The existing closed ledger DTO stores
// its event-specific commitment as canonical JSON in the otherwise unused role
// slot, so V4RunLedger authenticates these bytes without a mutable sidecar.
type importBinding = proof.ImportBinding

func (r *run) publishImport(lock *proof.RunMutation, stage *proof.PinnedDir, trust string, s importSource, rec verifier.Receipt) (RunMeta, error) {
	var zero RunMeta
	meta := RunMeta{Status: proved, Stage4Mode: "imported_verified", ProverFamily: r.problem.ProverFamily, ContributingFamilies: slices.Clone(s.families), SimplifyOutcome: "pending"}
	slices.Sort(meta.ContributingFamilies)
	if err := meta.checkFamilies(r.problem, r.policy); err != nil {
		return zero, err
	}
	graph, err := importGraph(s.files, rec.ResolvedProofDecl)
	if err != nil {
		return zero, err
	}
	audit, err := novelty.Canonical(rec)
	if err != nil {
		return zero, err
	}
	g, err := generationForWithOpenProver(meta, GuardState{Status: proved}, graph, s.files, audit, r.problem.RunID, r.problem.ChallengeSHA256, nil, s.openProver)
	if err != nil {
		return zero, err
	}
	binding, err := novelty.Canonical(importBinding{
		SourceRunID: s.runID, SourceProvenanceSHA256: s.provenanceHash, SourceAuditSHA256: s.auditHash,
		BaselineAuditSHA256: digest(audit), SourceProvenanceJSON: s.sourceProvenance,
	})
	if err != nil {
		return zero, err
	}
	auth := proof.Authority{TrustDir: trust, Policy: r.policy}
	// Check signing on the exact first event before creating append-only
	// files. An absent or mismatched private key must leave a retryable run.
	event := proof.RunLedgerEntry{SchemaVersion: proof.ImportEventSchema, Seq: 1, RunID: r.problem.RunID,
		Event: "import_event", Role: string(binding), TimestampUTC: time.Now().UTC().Format(time.RFC3339Nano)}
	if _, err := novelty.SignV3(trust, r.policy, novelty.V4RunLedger, event); err != nil {
		return zero, err
	}
	event.Seq = 0 // assigned under the ledger lock by AppendRunLedger
	if err := stage.Verify(); err != nil {
		return zero, err
	}
	root := r.root.Name()
	if err := proof.InitProofLogs(root); err != nil {
		return zero, err
	}
	if err := proof.InitVault(root); err != nil {
		return zero, err
	}
	if s.trace != nil {
		if err := stage.WriteAtomic("citations_trace.json", s.trace); err != nil {
			return zero, err
		}
	}
	entry, err := proof.AppendRunLedger(root, auth, event)
	if err != nil || entry.Seq != 1 {
		return zero, errors.Join(err, errors.New("import ledger initialization failed"))
	}
	if err := lock.CommitGeneration(auth, g); err != nil {
		return zero, errors.Join(err, lock.RecoverCommit(auth))
	}
	return meta, nil
}

// ProofImport re-verifies authenticated bytes. Neither a historical proof nor
// the source's admission grants permission to compute on the destination.
func ProofImport(ctx context.Context, opts ImportOptions) (RunMeta, error) {
	return proofImport(ctx, opts, verifier.Verify, nil)
}

func proofImport(ctx context.Context, o ImportOptions, verify verifyFunc, budget *proof.Budget) (RunMeta, error) {
	var zero RunMeta
	if o.TrustDir == "" {
		return zero, errUnsafe
	}
	trust, err := filepath.Abs(o.TrustDir)
	if err != nil {
		return zero, err
	}
	dest, err := openDir(o.RunDir)
	if err != nil {
		return zero, err
	}
	defer dest.Close()
	src, err := openDir(o.SourceRunDir)
	if err != nil {
		return zero, err
	}
	defer src.Close()
	for _, path := range []string{dest.Name(), src.Name()} {
		if rel, err := filepath.Rel(path, trust); err != nil || filepath.IsLocal(rel) {
			return zero, errors.New("external trust root required")
		}
	}
	r := &run{root: dest, policyPath: filepath.Join(trust, "clearance-policy.json")}
	if err := r.importAdmission(ctx); err != nil {
		return zero, err
	}
	source, err := authenticateSource(src, r.policy, r.problem.ChallengeSHA256, o.LegacyAttestation)
	if err != nil {
		return zero, err
	}
	// Do not invent a contribution just to satisfy the destination's
	// prover field (which also grants Stage 4.5 model authority).
	if !slices.Contains(source.families, r.problem.ProverFamily) {
		return zero, errors.New("destination prover did not contribute to the authenticated proof")
	}
	if budget == nil {
		budget, err = proof.NewBudget()
		if err != nil {
			return zero, err
		}
		defer budget.Close()
	}
	lock, err := proof.AcquireRunMutationExclusive(dest.Name())
	if err != nil {
		return zero, err
	}
	defer lock.Close()
	stage, err := proof.PinDir(filepath.Join(dest.Name(), proofDir))
	if err != nil {
		return zero, err
	}
	defer stage.Close()
	const lease = proofDir + "/.run_mutation.lock"
	before, err := inspect(dest, lease)
	if err != nil {
		return zero, err
	}
	problem, policy := r.problem, r.policy.Digest()
	recheck := func() error {
		if st, err := inspect(dest, lease); err != nil || !os.SameFile(before, st) || stage.Verify() != nil {
			return errRotated
		}
		if err := r.importAdmission(ctx); err != nil {
			return err
		}
		if !reflect.DeepEqual(problem, r.problem) || policy != r.policy.Digest() {
			return errors.New("destination changed during import")
		}
		return nil
	}
	rec, err := r.verifyImport(ctx, o.LeanRoot, source, verify, budget, recheck)
	if err != nil {
		return zero, err
	}
	if err := recheck(); err != nil {
		return zero, err
	}
	return r.publishImport(lock, stage, trust, source, rec)
}
