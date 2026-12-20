package proof

import (
	"bytes"
	"crypto/ed25519"
	"errors"
	"fmt"
	"os"
	"slices"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/novelty"
)

const (
	proofDir         = "04_proof"
	ledgerName       = "run_ledger.jsonl"
	obstructionsName = "obstructions.jsonl"
	falsifyName      = "falsify_log.jsonl"
	warningsName     = "falsify_warnings.jsonl"
)

// Authority is supplied by the trusted controller, never deserialized from a
// run. Readers only need the policy, not access to the key directory.
type Authority struct {
	TrustDir string
	Policy   novelty.Policy
}

func openStage(runRoot string, create bool) (*PinnedDir, error) {
	root, err := PinDir(runRoot)
	if err != nil {
		return nil, err
	}
	defer root.Close()
	return root.subdir(proofDir, create)
}

// InitProofLogs creates missing logs without ever truncating an existing one.
func InitProofLogs(runRoot string) error {
	d, err := openStage(runRoot, true)
	if err != nil {
		return err
	}
	defer d.Close()
	for _, name := range []string{obstructionsName, falsifyName, warningsName, ledgerName} {
		f, err := d.openRegular(name, os.O_WRONLY|os.O_APPEND|os.O_CREATE, 0600)
		if err != nil {
			return err
		}
		if err := errors.Join(f.Sync(), f.Close()); err != nil {
			return err
		}
	}
	return d.dir.Sync()
}

// Each append is a single O_APPEND write. A torn last line is evidence of a
// failure, not permission to truncate the log or silently discard a suffix.
func appendLine(d *PinnedDir, name string, makeLine func([]byte) (any, error)) error {
	f, err := lockFile(d, name, os.O_RDWR|os.O_APPEND|os.O_CREATE, syscall.LOCK_EX)
	if err != nil {
		return err
	}
	defer f.Close()
	raw, err := d.readOpen(f, name, maxArtifact)
	if err != nil {
		return err
	}
	if len(raw) > 0 && raw[len(raw)-1] != '\n' {
		return fmt.Errorf("%w: torn log", ErrInvalid)
	}
	entry, err := makeLine(raw)
	if err != nil {
		return err
	}
	line, err := novelty.Canonical(entry)
	if err != nil {
		return err
	}
	if len(raw)+len(line)+1 > maxArtifact {
		return fmt.Errorf("%w: log size", ErrInvalid)
	}
	if err = d.checkFile(f, name); err != nil {
		return err
	}
	if _, err = f.Write(append(line, '\n')); err != nil {
		return err
	}
	if err = f.Sync(); err != nil {
		return err
	}
	if err = d.dir.Sync(); err != nil {
		return err
	}
	return d.checkFile(f, name)
}

// Validate every complete record on sealing; a newline alone is not proof
// that a previous writer supplied a closed, statement-bound schema.
func checkEvidence(name string, raw []byte) error {
	for len(raw) > 0 {
		line, rest, ok := bytes.Cut(raw, []byte{'\n'})
		if !ok {
			return fmt.Errorf("%w: torn %s", ErrInvalid, name)
		}
		var err error
		switch name {
		case obstructionsName:
			err = Decode(line, &ObstructionEvent{})
		case falsifyName:
			err = Decode(line, &SubLemmaScreenRecord{})
		case warningsName:
			err = Decode(line, &FalsifyWarning{})
		default:
			return ErrInvalid
		}
		if err != nil {
			return fmt.Errorf("%s: %w", name, err)
		}
		raw = rest
	}
	return nil
}

// Serialized by .helper_screen.lock, including retries after a crash before screen publication.
func appendWarnings(d *PinnedDir, warnings []FalsifyWarning) error {
	if len(warnings) == 0 {
		return nil
	}
	existing, err := readEvidence[FalsifyWarning](d, warningsName)
	if err != nil {
		return err
	}
	seen := map[string]bool{}
	for _, w := range existing {
		seen[w.WarningID] = true
	}
	for _, w := range warnings {
		if seen[w.WarningID] {
			continue
		}
		if err := appendLine(d, warningsName, func([]byte) (any, error) { return w, w.Validate() }); err != nil {
			return err
		}
		seen[w.WarningID] = true
	}
	return nil
}

func appendEvidence(root, name string, entry interface{ Validate() error }) error {
	if err := entry.Validate(); err != nil {
		return err
	}
	d, err := openStage(root, true)
	if err != nil {
		return err
	}
	defer d.Close()
	return appendLine(d, name, func([]byte) (any, error) { return entry, nil })
}
func AppendObstruction(runRoot string, e ObstructionEvent) error {
	return appendEvidence(runRoot, obstructionsName, e)
}
func AppendFalsify(runRoot string, r SubLemmaScreenRecord) error {
	return appendEvidence(runRoot, falsifyName, r)
}

func (e RunLedgerEntry) Validate() error {
	if !nonempty(e.RunID) || e.Seq == 0 || e.Seq > 1<<53-1 || !validTime(e.TimestampUTC) || e.Epoch < 0 {
		return ErrInvalid
	}
	if e.Seq == 1 && e.PrevEntrySHA256 != "" || e.Seq > 1 && !hashes(e.PrevEntrySHA256) {
		return ErrInvalid
	}
	if e.Family != "" && !oneOf(e.Family, "openai", "google") {
		return ErrInvalid
	}
	if e.Event == "import_event" {
		if e.SchemaVersion != ImportEventSchema || e.Seq != 1 {
			return ErrInvalid
		}
		return nil
	}
	if e.SchemaVersion != RunLedgerSchema {
		return ErrInvalid
	}
	switch e.Event {
	case "contributor_enrolled":
		if e.Family == "" {
			return ErrInvalid
		}
	case "epoch_reserved":
		if e.Epoch < 1 {
			return ErrInvalid
		}
	case "worker_launched", "worker_retired":
		if !nonempty(e.ControllerTabID) || e.Event == "worker_launched" && e.Family == "" {
			return ErrInvalid
		}
	case "simplify_launch", "simplify_rollback", "recovery_interrupted", "recovery_preserved_proved":
	default:
		return ErrInvalid
	}
	return nil
}

// Digest hashes the canonical, signed entry excluding the JSONL separator.
func (e RunLedgerEntry) Digest() string {
	raw, err := novelty.Canonical(e)
	if err != nil {
		return ""
	}
	return digest(raw)
}

func parseLedger(raw []byte, policy novelty.Policy, runID string) ([]RunLedgerEntry, error) {
	var entries []RunLedgerEntry
	prev := ""
	for len(raw) > 0 {
		line, rest, ok := bytes.Cut(raw, []byte{'\n'})
		var e RunLedgerEntry
		if !ok || Decode(line, &e) != nil || e.Seq != uint64(len(entries))+1 || e.RunID != runID || e.PrevEntrySHA256 != prev {
			return nil, fmt.Errorf("%w: ledger chain at seq %d", ErrInvalid, len(entries)+1)
		}
		prev = digest(line)
		if e.Digest() != prev || !novelty.VerifyV3(policy, novelty.V4RunLedger, e, e.Signature) {
			return nil, fmt.Errorf("%w: ledger authentication at seq %d", ErrInvalid, e.Seq)
		}
		entries = append(entries, e)
		raw = rest
	}
	return entries, nil
}

// AppendRunLedger assigns the sequence and predecessor only under the log
// lock and signs only after replaying the complete existing chain.
func AppendRunLedger(runRoot string, auth Authority, event RunLedgerEntry) (RunLedgerEntry, error) {
	d, err := openStage(runRoot, true)
	if err != nil {
		return RunLedgerEntry{}, err
	}
	defer d.Close()
	return appendLedger(d, auth, event)
}

func appendLedger(d *PinnedDir, auth Authority, e RunLedgerEntry) (RunLedgerEntry, error) {
	if e.Seq != 0 || e.PrevEntrySHA256 != "" || len(e.Signature) != 0 {
		return RunLedgerEntry{}, ErrInvalid
	}
	err := appendLine(d, ledgerName, func(raw []byte) (any, error) {
		entries, err := parseLedger(raw, auth.Policy, e.RunID)
		if err != nil {
			return nil, err
		}
		e.Seq = uint64(len(entries)) + 1
		if len(entries) > 0 {
			e.PrevEntrySHA256 = entries[len(entries)-1].Digest()
		}
		if e.TimestampUTC == "" {
			e.TimestampUTC = time.Now().UTC().Format(time.RFC3339Nano)
		}
		if e.SchemaVersion == "" {
			e.SchemaVersion = RunLedgerSchema
			if e.Event == "import_event" {
				e.SchemaVersion = ImportEventSchema
			}
		}
		if err := e.Validate(); err != nil {
			return nil, err
		}
		e.Signature, err = novelty.SignV3(auth.TrustDir, auth.Policy, novelty.V4RunLedger, e)
		return e, err
	})
	if err != nil {
		return RunLedgerEntry{}, err
	}
	return e, nil
}

func readLedger(d *PinnedDir, policy novelty.Policy, runID string) ([]RunLedgerEntry, error) {
	f, err := lockFile(d, ledgerName, os.O_RDONLY, syscall.LOCK_SH)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	raw, err := d.readOpen(f, ledgerName, maxArtifact)
	if err != nil {
		return nil, err
	}
	if len(raw) == 0 {
		return nil, fmt.Errorf("%w: empty ledger", ErrInvalid)
	}
	return parseLedger(raw, policy, runID)
}

func VerifyRunLedger(runRoot string, policy novelty.Policy, runID string) ([]RunLedgerEntry, error) {
	d, err := openStage(runRoot, false)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	return readLedger(d, policy, runID)
}

func (p ProofProvenance) Validate() error {
	if p.SchemaVersion != ProofProvenanceSchema || !nonempty(p.EngineVersion) || !nonempty(p.RunID) || p.LedgerHeadSeq == 0 || p.LedgerHeadSeq > 1<<53-1 {
		return ErrInvalid
	}
	if !validFamilies(p.ProverFamily, p.ContributingFamilies) || p.StrategistFamily != "" && !slices.Contains(p.ContributingFamilies, p.StrategistFamily) {
		return ErrInvalid
	}
	if !oneOf(p.Stage4Mode, "fast_pass", "blueprint_portfolio", "imported_verified") || !oneOf(p.Status, "proved", "budget_exhausted", "interrupted", "barrier_documented") {
		return ErrInvalid
	}
	if !hashes(p.ChallengeSHA256, p.LedgerHeadSHA256, p.RunMetaSHA256, p.GuardStateSHA256, p.ProofGraphSHA256, p.FalsifyLogSHA256, p.ObstructionsSHA256, p.LemmaVaultIndexSHA256) {
		return ErrInvalid
	}
	if p.Status == "proved" && !hashes(p.AuditReceiptSHA256, p.SimplifyReceiptSHA256) || oneOf(p.Status, "budget_exhausted", "barrier_documented") && !hashes(p.BarrierReportSHA256) {
		return ErrInvalid
	}
	for _, h := range []string{p.AuditReceiptSHA256, p.SimplifyReceiptSHA256, p.BarrierReportSHA256, p.CitationsTraceSHA256} {
		if h != "" && !hashes(h) {
			return ErrInvalid
		}
	}
	return nil
}
func (e ProofEnvelope) Validate() error {
	if len(e.Signature) != ed25519.SignatureSize {
		return ErrInvalid
	}
	return e.Provenance.Validate()
}
func (e ProofEnvelope) Verify(policy novelty.Policy) error {
	if e.Validate() != nil || !novelty.VerifyV3(policy, novelty.V4ProofMeta, e.Provenance, e.Signature) {
		return fmt.Errorf("%w: proof signature", ErrInvalid)
	}
	return nil
}

// checkHead accepts an older committed generation only if the *entire* suffix
// was independently verified and contains no new compute or contributors.
func (p ProofProvenance) checkHead(entries []RunLedgerEntry) error {
	if p.LedgerHeadSeq == 0 || uint64(len(entries)) < p.LedgerHeadSeq || entries[p.LedgerHeadSeq-1].Digest() != p.LedgerHeadSHA256 {
		return fmt.Errorf("%w: ledger tip", ErrInvalid)
	}
	for _, e := range entries {
		if e.RunID != p.RunID || e.Family != "" && !slices.Contains(p.ContributingFamilies, e.Family) {
			return fmt.Errorf("%w: ledger contributor", ErrInvalid)
		}
		if e.Seq > p.LedgerHeadSeq && !strings.HasPrefix(e.Event, "simplify_") && !strings.HasPrefix(e.Event, "recovery_") {
			return fmt.Errorf("%w: unbound ledger event", ErrInvalid)
		}
	}
	return nil
}
