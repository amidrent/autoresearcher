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
	if e.Family != "" && !oneOf(e.Family, "openai", "google", "deepseek") {
		return ErrInvalid
	}
	if err := e.validateArtifact(); err != nil {
		return err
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
		if e.Epoch < 1 || !oneOf(e.Role, "", "local_test", "fast_pass", "blueprint_portfolio") {
			return ErrInvalid
		}
	case "worker_launched", "worker_retired":
		if !nonempty(e.ControllerTabID) || e.Event == "worker_launched" && e.Family == "" {
			return ErrInvalid
		}
	case "critic_reviewed", "open_prover_attempt", "colab_session_settled": // checked by validateArtifact
	case "simplify_launch", "simplify_rollback", "recovery_interrupted", "recovery_preserved_proved":
	default:
		return ErrInvalid
	}
	return nil
}

func (e RunLedgerEntry) validateArtifact() error {
	switch e.Event {
	case "critic_reviewed":
		var c criticLedgerCommitment
		if e.Family == "" || !workerTabPattern.MatchString(e.ControllerTabID) || Decode([]byte(e.Role), &c) != nil {
			return fmt.Errorf("%w: critic commitment", ErrInvalid)
		}
		if raw, err := novelty.Canonical(c); err != nil || string(raw) != e.Role {
			return fmt.Errorf("%w: noncanonical critic commitment", ErrInvalid)
		}
	case "open_prover_attempt", "colab_session_settled":
		if e.Family != "" || e.Role != "leaf-prover" || !sessionPattern.MatchString(e.ControllerTabID) {
			return fmt.Errorf("%w: Colab identity", ErrInvalid)
		}
	default:
		if e.ArtifactSHA256 != "" {
			return fmt.Errorf("%w: unexpected artifact commitment", ErrInvalid)
		}
		return nil
	}
	if e.Epoch < 1 || !hashes(e.ArtifactSHA256) {
		return fmt.Errorf("%w: artifact epoch or digest", ErrInvalid)
	}
	return nil
}

// AvailablePCFamilies excludes every contributor, not just the last worker.
// L3's vote allowlist is not the PC key inventory.
func AvailablePCFamilies(policy novelty.Policy, contributors []string) []string {
	var clean []string
	for _, f := range []string{"anthropic", "deepseek", "google", "openai"} {
		if policy.RedTeamPubs[f] != nil && !slices.Contains(contributors, f) {
			clean = append(clean, f)
		}
	}
	return clean
}

// LedgerState is a pure replay projection. It deliberately has no run root:
// missing files and unledgered publications belong to recovery, not replay.
type LedgerState struct {
	Families                                    []string
	Pending                                     map[string]RunLedgerEntry
	Epochs                                      int
	CurrentMode, StrategistFamily, LastRecovery string
	Imported, TestOnly, Polish                  bool
	seen, artifacts, settled                    map[string]bool
	retired                                     map[string]RunLedgerEntry
}

func ReplayRunLedger(entries []RunLedgerEntry) (LedgerState, error) {
	s := LedgerState{Pending: map[string]RunLedgerEntry{}, retired: map[string]RunLedgerEntry{},
		seen: map[string]bool{}, artifacts: map[string]bool{}, settled: map[string]bool{}}
	for i, e := range entries {
		if e.validateArtifact() != nil || s.apply(e) != nil {
			return LedgerState{}, fmt.Errorf("%w: %s at ledger sequence %d", ErrInvalid, e.Event, i+1)
		}
	}
	slices.Sort(s.Families)
	return s, nil
}

func (s *LedgerState) proofOpen() bool { return !s.Imported && !s.Polish && s.LastRecovery == "" }

func (s *LedgerState) portfolio(e RunLedgerEntry) bool {
	return s.proofOpen() && s.Epochs >= 1 && e.Epoch == s.Epochs && s.CurrentMode == "blueprint_portfolio"
}

func (s *LedgerState) apply(e RunLedgerEntry) error {
	switch e.Event {
	case "contributor_enrolled":
		return s.enroll(e)
	case "import_event":
		if !s.proofOpen() || len(s.Families) != 0 {
			return ErrInvalid
		}
		s.Imported = true
	case "epoch_reserved":
		return s.reserve(e)
	case "worker_launched", "simplify_launch":
		return s.launch(e)
	case "worker_retired":
		return s.retire(e)
	case "critic_reviewed", "open_prover_attempt", "colab_session_settled":
		return s.artifact(e)
	case "simplify_rollback":
		s.Polish = true
	case "recovery_preserved_proved", "recovery_interrupted":
		return s.recovered(e.Event)
	default:
		return ErrInvalid
	}
	return nil
}

func (s *LedgerState) enroll(e RunLedgerEntry) error {
	families := append(s.Families, e.Family)
	if !s.proofOpen() || s.Epochs != 0 || !validFamilies(e.Family, families) {
		return ErrInvalid
	}
	s.Families = families
	s.TestOnly = s.TestOnly || e.Role == "local_test"
	if e.Role == "strategist" {
		if s.StrategistFamily != "" {
			return ErrInvalid
		}
		s.StrategistFamily = e.Family
	}
	return nil
}

func (s *LedgerState) reserve(e RunLedgerEntry) error {
	if !s.proofOpen() || e.Epoch != s.Epochs+1 || len(s.Families) == 0 || len(s.Pending) > 0 ||
		!oneOf(e.Role, "", "local_test", "fast_pass", "blueprint_portfolio") || e.Role == "local_test" && !s.TestOnly {
		return ErrInvalid
	}
	s.Epochs, s.CurrentMode = e.Epoch, e.Role
	return nil
}

func (s *LedgerState) launch(e RunLedgerEntry) error {
	if e.Event == "simplify_launch" {
		s.Polish = true
		if e.ControllerTabID == "" {
			return nil // deterministic compressor
		}
	} else {
		if !s.proofOpen() || s.Epochs < 1 || !slices.Contains(s.Families, e.Family) || e.Epoch != 0 && e.Epoch != s.Epochs {
			return ErrInvalid
		}
		if e.Role == "critic" && !s.portfolio(e) {
			return ErrInvalid
		}
		if e.Role == "strategist" {
			if s.StrategistFamily != "" && s.StrategistFamily != e.Family {
				return ErrInvalid
			}
			s.StrategistFamily = e.Family
		}
	}
	if s.seen[e.ControllerTabID] || !workerTabPattern.MatchString(e.ControllerTabID) {
		return ErrInvalid
	}
	s.seen[e.ControllerTabID] = true
	s.Pending[e.ControllerTabID] = e
	return nil
}

func (s *LedgerState) retire(e RunLedgerEntry) error {
	launch, ok := s.Pending[e.ControllerTabID]
	if !ok || launch.Event != "worker_launched" || e.Family != "" && launch.Family != e.Family || e.Epoch != 0 && launch.Epoch != e.Epoch || e.Role != "" && launch.Role != e.Role {
		return ErrInvalid
	}
	if launch.Role == "critic" {
		// Unlike legacy workers, a critic never had an abbreviated retirement.
		if e.Role != launch.Role || e.Family != launch.Family || e.Epoch != launch.Epoch {
			return ErrInvalid
		}
		s.retired[e.ControllerTabID] = launch
	}
	delete(s.Pending, e.ControllerTabID)
	return nil
}

func (s *LedgerState) artifact(e RunLedgerEntry) error {
	if !s.portfolio(e) || s.artifacts[e.ArtifactSHA256] {
		return ErrInvalid
	}
	s.artifacts[e.ArtifactSHA256] = true
	if e.Event == "critic_reviewed" {
		launch := s.retired[e.ControllerTabID]
		if launch.Role != "critic" || launch.Family != e.Family || launch.Epoch != e.Epoch || !slices.Contains(s.Families, e.Family) {
			return ErrInvalid
		}
		delete(s.retired, e.ControllerTabID)
		return nil
	}
	// Recovery can settle first, then checkpoint a pre-existing complete
	// record. Physical replay still forbids inference after teardown.
	if e.Event == "colab_session_settled" {
		if s.settled[e.ControllerTabID] {
			return ErrInvalid
		}
		s.settled[e.ControllerTabID] = true
	}
	return nil
}

func (s *LedgerState) recovered(event string) error {
	if s.LastRecovery != "" && s.LastRecovery != event {
		return ErrInvalid
	}
	s.LastRecovery = event
	if event == "recovery_preserved_proved" {
		for id, launch := range s.Pending {
			if launch.Event == "simplify_launch" {
				delete(s.Pending, id)
			}
		}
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
		// This is a live signing boundary, not an archival replay. A v2
		// three-key policy cannot launch a two-family proof today.
		if e.Event == "worker_launched" {
			state, err := ReplayRunLedger(entries)
			if err != nil || len(AvailablePCFamilies(auth.Policy, state.Families)) < 2 {
				return nil, fmt.Errorf("%w: insufficient independent PC families", ErrInvalid)
			}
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
	entries, err := parseLedger(raw, policy, runID)
	if err != nil {
		return nil, err
	}
	if _, err := ReplayRunLedger(entries); err != nil {
		return nil, err
	}
	return entries, nil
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
	if !oneOf(p.SchemaVersion, ProofProvenanceSchemaV1, ProofProvenanceSchema) || !nonempty(p.EngineVersion) || !nonempty(p.RunID) || p.LedgerHeadSeq == 0 || p.LedgerHeadSeq > 1<<53-1 {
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
	if err := p.validateCompute(); err != nil {
		return err
	}
	for _, h := range []string{p.AuditReceiptSHA256, p.SimplifyReceiptSHA256, p.BarrierReportSHA256, p.CitationsTraceSHA256, p.CriticReviewsSHA256, p.ColabEgressSHA256} {
		if h != "" && !hashes(h) {
			return ErrInvalid
		}
	}
	return nil
}

func (p ProofProvenance) validateCompute() error {
	if p.SchemaVersion == ProofProvenanceSchemaV1 {
		if p.OpenProverModels != nil || p.InheritedOpenProverModels != nil || p.CriticReviewsSHA256 != "" || p.ColabEgressSHA256 != "" {
			return ErrInvalid
		}
		return nil
	}
	if p.Stage4Mode != "blueprint_portfolio" && (len(p.OpenProverModels) != 0 || p.ColabEgressSHA256 != "" || p.CriticReviewsSHA256 != "") {
		return fmt.Errorf("%w: local portfolio compute outside portfolio", ErrInvalid)
	}
	if p.Stage4Mode == "imported_verified" {
		return validateAttributions(p.InheritedOpenProverModels)
	}
	if len(p.InheritedOpenProverModels) != 0 || (p.ColabEgressSHA256 != "") != (len(p.OpenProverModels) > 0) {
		return fmt.Errorf("%w: open prover attribution", ErrInvalid)
	}
	return validateAttributions(p.OpenProverModels)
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
		if (p.SchemaVersion == ProofProvenanceSchemaV1 || p.Stage4Mode != "blueprint_portfolio") && (e.ArtifactSHA256 != "" || e.Role == "critic") {
			return fmt.Errorf("%w: unexpected portfolio event", ErrInvalid)
		}
		if e.RunID != p.RunID || e.Family != "" && !slices.Contains(p.ContributingFamilies, e.Family) {
			return fmt.Errorf("%w: ledger contributor", ErrInvalid)
		}
		if e.Seq > p.LedgerHeadSeq && !strings.HasPrefix(e.Event, "simplify_") && !strings.HasPrefix(e.Event, "recovery_") {
			return fmt.Errorf("%w: unbound ledger event", ErrInvalid)
		}
	}
	return nil
}
