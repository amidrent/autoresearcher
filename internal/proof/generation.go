package proof

import (
	"bytes"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"reflect"
	"slices"
	"strings"
	"syscall"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
)

const (
	auditName      = "audit-receipt.json"
	metaName       = "run_meta.json"
	guardName      = "guard_state.json"
	graphName      = "proof_graph.json"
	stateName      = "simplify_state.json"
	simplifyName   = "simplify_receipt.json"
	provenanceName = "proof_provenance.json"
)

// Checksummed byte-for-byte. Logs, the immutable vault and citations are
// run-wide inputs, not replaceable generation files. In particular the ledger
// is never a member of this list, a snapshot, or a rollback destination.
var generationNames = []string{auditName, metaName, guardName, graphName, stateName, simplifyName, provenanceName}

// Generation contains a frozen verification result. Solution keys include the
// Studio/receipt prefix "Solution/". Hashes and the signature are computed by
// the controller, never taken on trust from the producer.
type Generation struct {
	Solution        map[string][]byte
	AuditReceipt    []byte
	RunMeta         []byte
	GuardState      []byte
	ProofGraph      []byte
	SimplifyState   []byte
	SimplifyReceipt []byte
	Provenance      ProofProvenance
}

type generationFiles map[string][]byte

func (g Generation) files() (generationFiles, error) {
	files := generationFiles{auditName: g.AuditReceipt, metaName: g.RunMeta, guardName: g.GuardState, graphName: g.ProofGraph, stateName: g.SimplifyState, simplifyName: g.SimplifyReceipt}
	for name, data := range g.Solution {
		if !solutionFile(name) || len(data) == 0 || len(data) > maxArtifact {
			return nil, ErrUnsafePath
		}
		files[name] = data
	}
	for name, data := range files {
		if len(data) == 0 || len(data) > maxArtifact {
			return nil, fmt.Errorf("%w: missing or oversized %s", ErrInvalid, name)
		}
		files[name] = bytes.Clone(data)
	}
	return files, nil
}

func (files generationFiles) manifest() map[string]string {
	m := make(map[string]string, len(files))
	for name, data := range files {
		m[name] = digest(data)
	}
	return m
}

func collectSolution(d *PinnedDir, prefix string, files generationFiles) error {
	dir, err := openAt(d.dir, ".", syscall.O_DIRECTORY, 0)
	if err != nil {
		return err
	}
	defer dir.Close()
	entries, err := dir.ReadDir(-1)
	if err != nil {
		return err
	}
	for _, ent := range entries {
		name := ent.Name()
		if !local(name) || strings.HasPrefix(name, ".") {
			return ErrUnsafePath
		}
		if ent.IsDir() {
			child, err := d.subdir(name, false)
			if err != nil {
				return err
			}
			err = collectSolution(child, prefix+name+"/", files)
			child.Close()
			if err != nil {
				return err
			}
			continue
		}
		if !solutionFile(prefix + name) {
			return ErrUnsafePath
		}
		raw, err := d.ReadFile(name, maxArtifact)
		if err != nil {
			return err
		}
		files[prefix+name] = raw
	}
	return d.Verify()
}

func (m *RunMutation) livePath(name string) (*PinnedDir, string) {
	if name == auditName {
		return m.root, "05_verify/" + auditName
	}
	return m.stage, name
}

func (m *RunMutation) liveFiles() (generationFiles, bool, error) {
	files := generationFiles{}
	for _, name := range generationNames {
		d, path := m.livePath(name)
		raw, err := d.ReadFile(path, maxArtifact)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil {
			return nil, false, err
		}
		files[name] = raw
	}
	sol, err := m.stage.subdir("Solution", false)
	if errors.Is(err, fs.ErrNotExist) {
		return files, false, nil
	}
	if err != nil {
		return nil, false, err
	}
	defer sol.Close()
	return files, true, collectSolution(sol, "Solution/", files)
}

// The verifier receipt is the signed provenance's binding to all Solution
// bytes, not just the files mentioned by materialized graph nodes.
func (files generationFiles) checkAudit(p ProofProvenance) error {
	var r verifier.Receipt
	if novelty.Decode(files[auditName], &r) != nil || r.SchemaVersion != "ar-v6.audit.v1" || r.ChallengeSHA256 != p.ChallengeSHA256 || r.Status != "verified" || r.FailureCode != "" || r.Outcome != "" {
		return fmt.Errorf("%w: verifier receipt", ErrInvalid)
	}
	if !r.ComparatorPass || !r.LeancheckerPass || !r.SandboxEnforced || r.SandboxBackend != "bwrap-unshare-net" || !standardAxioms(r.Axioms) || r.SorryCount != 0 || len(r.SolutionFiles) == 0 {
		return fmt.Errorf("%w: missing kernel evidence", ErrInvalid)
	}
	seen := map[string]bool{}
	for _, f := range r.SolutionFiles {
		data := files[f.Path]
		if seen[f.Path] || !solutionFile(f.Path) || len(data) == 0 || digest(data) != f.SHA256 {
			return fmt.Errorf("%w: verifier inventory", ErrInvalid)
		}
		seen[f.Path] = true
	}
	for path := range files {
		if solutionFile(path) && !seen[path] {
			return fmt.Errorf("%w: unaudited file", ErrInvalid)
		}
	}
	return nil
}

// This projection stays below pipeline. The pipeline additionally enforces
// mode, budget caps, counters, per-helper screening and admission.
type generationMeta struct {
	ProverFamily         string   `json:"prover_family"`
	ContributingFamilies []string `json:"contributing_families,omitzero"`
	StrategistFamily     string   `json:"strategist_family,omitzero"`
	Stage4Mode           string   `json:"stage_4_mode,omitzero"`
	SimplifyOutcome      string   `json:"simplify_outcome,omitzero"`
	WallMinutes          int      `json:"wall_minutes"`
	WavesUsed            int      `json:"waves_used"`
	Status               string   `json:"status"`
}

func (files generationFiles) checkGeneration(p ProofProvenance) error {
	var meta generationMeta
	if novelty.Decode(files[metaName], &meta) != nil || meta.Status != p.Status || meta.ProverFamily != p.ProverFamily || meta.StrategistFamily != p.StrategistFamily || meta.Stage4Mode != p.Stage4Mode || !slices.Equal(meta.ContributingFamilies, p.ContributingFamilies) {
		return fmt.Errorf("%w: generation metadata", ErrInvalid)
	}
	var guard struct {
		WavesCompleted        int    `json:"waves_completed"`
		ConsecutiveStallWaves int    `json:"consecutive_stall_waves"`
		BestSorryCount        int    `json:"best_sorry_count"`
		Status                string `json:"status,omitzero"`
	}
	var graph ProofGraph
	if Decode(files[graphName], &graph) != nil || novelty.Decode(files[guardName], &guard) != nil ||
		guard.WavesCompleted != meta.WavesUsed || guard.Status != "" && guard.Status != p.Status {
		return fmt.Errorf("%w: graph or guard", ErrInvalid)
	}
	if p.Status != "proved" {
		return nil
	}
	if graph.Phase != "verified" {
		return fmt.Errorf("%w: non-final graph", ErrInvalid)
	}
	idx := LeanIndex{Sources: map[string]string{}}
	for _, n := range graph.Nodes {
		if n.File != "" {
			if err := idx.add(n, files[n.File]); err != nil {
				return err
			}
		}
	}
	var state SimplifyState
	var receipt SimplifyReceipt
	if Decode(files[stateName], &state) != nil || Decode(files[simplifyName], &receipt) != nil || receipt.Outcome != meta.SimplifyOutcome {
		return fmt.Errorf("%w: simplification metadata", ErrInvalid)
	}
	if receipt.Attempted && (receipt.FinalAuditSHA256 != digest(files[auditName]) || !state.Attempted || state.Status != receipt.Outcome) {
		return fmt.Errorf("%w: final audit binding", ErrInvalid)
	}
	return files.checkAudit(p)
}

func (m *RunMutation) bindArtifacts(p *ProofProvenance, files generationFiles) error {
	// Advisory only; do not change the signed provenance wire schema.
	if raw, err := m.stage.ReadFile(warningsName, maxArtifact); err == nil {
		if err := checkEvidence(warningsName, raw); err != nil {
			return err
		}
	} else if !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	p.RunMetaSHA256 = digest(files[metaName])
	p.GuardStateSHA256 = digest(files[guardName])
	p.ProofGraphSHA256 = digest(files[graphName])
	p.AuditReceiptSHA256, p.SimplifyReceiptSHA256 = "", ""
	if data, ok := files[auditName]; ok {
		p.AuditReceiptSHA256 = digest(data)
	}
	if data, ok := files[simplifyName]; ok {
		p.SimplifyReceiptSHA256 = digest(data)
	}
	for name, field := range map[string]*string{
		falsifyName: &p.FalsifyLogSHA256, obstructionsName: &p.ObstructionsSHA256,
		"citations_trace.json": &p.CitationsTraceSHA256, "BARRIER_REPORT.md": &p.BarrierReportSHA256,
	} {
		raw, err := m.stage.ReadFile(name, maxArtifact)
		if errors.Is(err, fs.ErrNotExist) && oneOf(name, "citations_trace.json", "BARRIER_REPORT.md") {
			*field = ""
			continue
		}
		if err != nil {
			return err
		}
		switch name {
		case falsifyName, obstructionsName:
			if err := checkEvidence(name, raw); err != nil {
				return err
			}
		case "citations_trace.json":
			if err := Decode(raw, &CitationsTrace{}); err != nil {
				return err
			}
		case "BARRIER_REPORT.md":
			if len(bytes.TrimSpace(raw)) == 0 {
				return ErrInvalid
			}
		}
		*field = digest(raw)
	}
	_, indexHash, err := verifiedIndex(m.stage, p.ChallengeSHA256)
	if err != nil {
		return err
	}
	p.LemmaVaultIndexSHA256 = indexHash
	return files.checkGeneration(*p)
}

func (m *RunMutation) seal(auth Authority, p ProofProvenance, files generationFiles) error {
	entries, err := readLedger(m.stage, auth.Policy, p.RunID)
	if err != nil {
		return err
	}
	p.LedgerHeadSeq = uint64(len(entries))
	p.LedgerHeadSHA256 = entries[len(entries)-1].Digest()
	if err = p.checkHead(entries); err != nil {
		return err
	}
	if err = m.bindArtifacts(&p, files); err != nil {
		return err
	}
	if err = p.Validate(); err != nil {
		return err
	}
	sig, err := novelty.SignV3(auth.TrustDir, auth.Policy, novelty.V4ProofMeta, p)
	if err != nil {
		return err
	}
	files[provenanceName], err = novelty.Canonical(ProofEnvelope{p, sig})
	return err
}

func (m *RunMutation) verifyFiles(policy novelty.Policy, files generationFiles) (ProofProvenance, error) {
	var env ProofEnvelope
	if err := Decode(files[provenanceName], &env); err != nil {
		return ProofProvenance{}, err
	}
	if err := env.Verify(policy); err != nil {
		return ProofProvenance{}, err
	}
	p := env.Provenance
	entries, err := readLedger(m.stage, policy, p.RunID)
	if err != nil {
		return ProofProvenance{}, err
	}
	if err = p.checkHead(entries); err != nil {
		return ProofProvenance{}, err
	}
	if err = m.bindArtifacts(&p, files); err != nil {
		return ProofProvenance{}, err
	}
	if !reflect.DeepEqual(env.Provenance, p) {
		return ProofProvenance{}, fmt.Errorf("%w: changed bound artifact", ErrInvalid)
	}
	return p, nil
}

// VerifyProvenance checks the signature, all bound files and the full ledger.
// A non-authoritative fixture remains non-authoritative: callers must check
// Authoritative and their required status before granting live admission.
func (m *RunMutation) VerifyProvenance(policy novelty.Policy) (ProofProvenance, error) {
	if err := m.check(false); err != nil {
		return ProofProvenance{}, err
	}
	files, _, err := m.liveFiles()
	if err != nil {
		return ProofProvenance{}, err
	}
	return m.verifyFiles(policy, files)
}

func VerifyProvenance(runRoot string, policy novelty.Policy) (ProofProvenance, error) {
	m, err := AcquireRunMutationShared(runRoot)
	if err != nil {
		return ProofProvenance{}, err
	}
	defer m.Close()
	return m.VerifyProvenance(policy)
}

// SealStoppedRun is for terminal pre-proof states only. Proved generations
// must pass through CommitGeneration, including on their first promotion.
func (m *RunMutation) SealStoppedRun(auth Authority, p ProofProvenance) error {
	if err := m.check(true); err != nil {
		return err
	}
	if p.Status == "proved" {
		return ErrInvalid
	}
	files, hasSolution, err := m.liveFiles()
	if err != nil {
		return err
	}
	if hasSolution || files[provenanceName] != nil {
		return ErrInvalid
	}
	if err = m.seal(auth, p, files); err != nil {
		return err
	}
	return m.stage.WriteAtomic(provenanceName, files[provenanceName])
}

func (m *RunMutation) validateTransition(auth Authority, prev, next generationFiles, hadSolution bool, p ProofProvenance) error {
	if p.Status != "proved" {
		return ErrInvalid
	}
	if hadSolution {
		old, err := m.verifyFiles(auth.Policy, prev)
		if err != nil {
			return err
		}
		if old.Status != "proved" || p.RunID != old.RunID || p.ChallengeSHA256 != old.ChallengeSHA256 || p.ProverFamily != old.ProverFamily || p.Authoritative != old.Authoritative || p.Stage4Mode != old.Stage4Mode {
			return fmt.Errorf("%w: proof identity drift", ErrInvalid)
		}
		for _, f := range old.ContributingFamilies {
			if !slices.Contains(p.ContributingFamilies, f) {
				return fmt.Errorf("%w: shrinking contributors", ErrInvalid)
			}
		}
	} else if prev[provenanceName] != nil {
		return fmt.Errorf("%w: existing terminal run", ErrInvalid)
	}
	var before, after ProofGraph
	if prev[graphName] != nil && (Decode(prev[graphName], &before) != nil || Decode(next[graphName], &after) != nil || after.GraphVersion <= before.GraphVersion) {
		return fmt.Errorf("%w: graph version did not increase", ErrInvalid)
	}
	return m.seal(auth, p, next)
}

func (files generationFiles) writeSnapshot(d *PinnedDir, manifestName string, includeSolution bool) (string, error) {
	for _, name := range slices.Sorted(maps.Keys(files)) {
		if !includeSolution && solutionFile(name) {
			continue
		}
		if err := d.WriteAtomic(name, files[name]); err != nil {
			return "", err
		}
	}
	raw, err := novelty.Canonical(files.manifest())
	if err != nil {
		return "", err
	}
	return digest(raw), d.WriteAtomic(manifestName, raw)
}
