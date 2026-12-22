package proof

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"syscall"
	"time"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
)

func utcStamp(t time.Time) string { return t.UTC().Format(time.RFC3339Nano) }

func colabCommitment(r ColabEgressRecord) RunLedgerEntry {
	event := "open_prover_attempt"
	if r.Phase == "session_settled" {
		event = "colab_session_settled"
	}
	return RunLedgerEntry{RunID: r.RunID, Epoch: r.Epoch, Event: event, Role: "leaf-prover", ControllerTabID: r.SessionName, ArtifactSHA256: r.EgressEventSHA256, TimestampUTC: r.TimestampUTC}
}

// Reuse the post-seal state machine to check the physical trace even when a
// crash has not yet allowed all of its ledger commitments to be signed. The
// expected commitments here are NOT evidence; reconcileLedger separately
// checks each actual signature, tab, epoch, and artifact digest.
func replayColabRecords(d *PinnedDir, records []ColabEgressRecord) (*egressReplay, error) {
	s := &egressReplay{
		ledger: artifactLedger{}, receipts: map[string]LeafAuditReceipt{}, sessions: map[string]*sessionEvidence{},
		last: map[string]ColabEgressRecord{}, models: map[proverTuple]*modelEvidence{}, interrupted: true,
	}
	if err := d.visitJSON(leafAuditDir, s.readReceipt); err != nil {
		return nil, err
	}
	for _, r := range records {
		if r.Phase == "complete" || r.Phase == "session_settled" {
			s.ledger[r.EgressEventSHA256] = colabCommitment(r)
		}
		if err := s.apply(r); err != nil {
			return nil, err
		}
	}
	return s, nil
}

func readColabRecords(d *PinnedDir, runID string) ([]ColabEgressRecord, error) {
	f, err := lockFile(d, egressName, os.O_RDONLY, syscall.LOCK_SH)
	if errors.Is(err, fs.ErrNotExist) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	defer f.Close()
	raw, err := d.readOpen(f, egressName, maxArtifact)
	if err != nil || len(raw) == 0 {
		return nil, ErrInvalid
	}
	return decodeEgress(raw, runID)
}

func colabLedgerIndex(entries []RunLedgerEntry) artifactLedger {
	idx := artifactLedger{}
	for _, e := range entries {
		if oneOf(e.Event, "open_prover_attempt", "colab_session_settled") {
			idx[e.ArtifactSHA256] = e
		}
	}
	return idx
}

func reconcileLedger(d *PinnedDir, auth Authority, runID string, rows []ColabEgressRecord, repair bool) error {
	entries, err := readLedger(d, auth.Policy, runID)
	if err != nil {
		return err
	}
	state, err := ReplayRunLedger(entries)
	if err != nil {
		return err
	}
	idx := colabLedgerIndex(entries)
	var missing []RunLedgerEntry
	for _, r := range rows {
		if r.Phase != "complete" && r.Phase != "session_settled" {
			continue
		}
		e := colabCommitment(r)
		if _, ok := idx[e.ArtifactSHA256]; ok {
			if _, err := idx.consume(e.ArtifactSHA256, e.Event, e.ControllerTabID, e.Epoch); err != nil {
				return err
			}
			continue
		}
		if !repair || state.apply(e) != nil {
			return fmt.Errorf("%w: invalid Colab commitment", ErrInvalid)
		}
		missing = append(missing, e)
	}
	if len(idx) != 0 {
		return fmt.Errorf("%w: missing Colab artifact", ErrInvalid)
	}
	for _, e := range missing {
		if _, err := appendLedger(d, auth, e); err != nil {
			return err
		}
	}
	return nil
}

// ReconcileEgressRecords runs under the controller's exclusive RunMutation,
// after CU teardown and before recovery_interrupted. It never calls a model,
// replays a tactic, or edits a branch. A missing settlement must come from the
// durable lease, never from an estimate reconstructed from prompts.
func ReconcileEgressRecords(runRoot string, auth Authority, runID string) error {
	d, err := openStage(runRoot, false)
	if err != nil {
		return err
	}
	defer d.Close()
	l, err := lockFile(d, ".colab_recovery.lock", os.O_CREATE|os.O_RDWR, syscall.LOCK_EX)
	if err != nil {
		return err
	}
	defer l.Close()
	rows, err := readColabRecords(d, runID)
	if err != nil {
		return err
	}
	s, err := replayColabRecords(d, rows)
	if err != nil {
		return err
	}
	for _, session := range s.sessions {
		if !session.settled {
			return ErrOrphanSessionUnconfirmed
		}
	}
	unclaimed := map[string]string{}
	for hash, a := range s.receipts {
		intent := s.last[a.CallID]
		if intent.Phase != "intent" || intent.Round != a.Round || unclaimed[a.CallID] != "" {
			return ErrInvalid
		}
		unclaimed[a.CallID] = hash
	}
	// s.last is terminal for complete AND interrupted. Check the full set of
	// proposed interrupted rows (including orphan receipt identities) first.
	var interrupted []ColabEgressRecord
	for _, call := range slices.Sorted(maps.Keys(s.last)) {
		r := s.last[call]
		if r.Phase != "intent" {
			continue
		}
		r.Phase, r.OrphanReceiptSHA256, r.TimestampUTC = "interrupted", unclaimed[call], utcStamp(time.Now())
		r.EgressEventSHA256 = r.EventDigest()
		if r.Validate() != nil || s.apply(r) != nil {
			return ErrInvalid
		}
		interrupted = append(interrupted, r)
	}
	if len(s.receipts) != 0 {
		return ErrInvalid
	}
	if err := reconcileLedger(d, auth, runID, rows, true); err != nil {
		return err
	}
	for _, r := range interrupted {
		if err := appendColabEgress(d, r); err != nil {
			return err
		}
	}
	return d.checkFile(l, ".colab_recovery.lock")
}

// ColabAttributions derives the generation payload only from finished,
// authenticated physical events. Counts include unsuccessful inference rounds.
func ColabAttributions(runRoot string, auth Authority, runID string) ([]OpenProverAttribution, error) {
	d, err := openStage(runRoot, false)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	rows, err := readColabRecords(d, runID)
	if err != nil {
		return nil, err
	}
	s, err := replayColabRecords(d, rows)
	if err != nil {
		return nil, err
	}
	if err := reconcileLedger(d, auth, runID, rows, false); err != nil {
		return nil, err
	}
	var out []OpenProverAttribution
	for tuple, m := range s.models {
		a := OpenProverAttribution{
			ModelID: tuple.repo, ModelRevisionSHA: tuple.revision, GPU: tuple.gpu, EffectiveDtype: tuple.dtype,
			Calls: m.calls, CumulativeCUMilli: m.paid, CumulativeCU: float64(m.paid) / 1000,
			VerifiedLeaves: len(m.leaves), VerifiedLeafBindings: []VerifiedLeafBinding{},
		}
		for _, hash := range slices.Sorted(maps.Keys(m.leaves)) {
			a.VerifiedLeafBindings = append(a.VerifiedLeafBindings, m.leaves[hash])
		}
		out = append(out, a)
	}
	slices.SortFunc(out, func(a, b OpenProverAttribution) int { return a.tuple().compare(b.tuple()) })
	if err := errors.Join(validateAttributions(out), s.checkTotals(out)); err != nil {
		return nil, err
	}
	return out, nil
}

func publishLeafAudit(d *PinnedDir, a LeafAuditReceipt) (string, error) {
	if err := a.Validate(); err != nil {
		return "", err
	}
	raw, err := novelty.Canonical(a)
	if err != nil {
		return "", err
	}
	h := digest(raw)
	return h, d.WriteImmutable(leafAuditDir+"/"+h+".json", raw)
}

func commitColabEvent(d *PinnedDir, auth Authority, r ColabEgressRecord) error {
	if r.Phase != "complete" && r.Phase != "session_settled" {
		return ErrInvalid
	}
	entries, err := readLedger(d, auth.Policy, r.RunID)
	if err != nil {
		return err
	}
	e := colabCommitment(r)
	if _, err := ReplayRunLedger(append(entries, e)); err != nil {
		return err
	}
	if err := appendColabEgress(d, r); err != nil {
		return err
	}
	_, err = appendLedger(d, auth, e)
	return err
}

// LeafProver owns one wave batch. The controller closes it on every exit;
// the watchdog can independently revoke the session during generation/Lean.
type LeafProver struct {
	controller *ColabCUController
	allow      *MathlibAllowlist
	hashes     PrivateHashes
	mu         sync.Mutex
	verify     func(context.Context, LeafVerifyOptions) (LeafVerifyResult, error)
}

func NewLeafProver(ctx context.Context, c *ColabCUController, runtime ToolRuntime, privateHygieneHashesPath string) (*LeafProver, error) {
	if c == nil {
		return nil, ErrInvalid
	}
	h, err := LoadPrivateHygieneHashes(privateHygieneHashesPath)
	if err != nil {
		return nil, err
	}
	_, root, err := runtime.roots()
	if err != nil {
		return nil, err
	}
	a, err := LoadMathlibAllowlist(ctx, c.opts.Authority.TrustDir, filepath.Join(root, "verification/lean"))
	if err != nil {
		return nil, err
	}
	return &LeafProver{controller: c, allow: a, hashes: h, verify: VerifyBranchLeaf}, nil
}

func (p *LeafProver) Close() error { return p.controller.Close() }

var modelBlock = regexp.MustCompile("(?s)```(?:lean4|lean)\\s*\\n(.*?)```")

// Extract only the body, never compiler commands, imports or a model-supplied
// statement. The position, statement and all module headers remain host-owned.
func candidateBody(text string, m SanitizeMap) (string, string, error) {
	if len(text) > 128<<10 || !utf8.ValidString(text) {
		return "", "", ErrInvalid
	}
	if blocks := modelBlock.FindAllStringSubmatch(text, -1); len(blocks) > 0 {
		text = blocks[len(blocks)-1][1]
	}
	clean, err := maskLeanComments(text)
	if err != nil {
		return "", "", ErrInvalid
	}
	tokens := scanLeanTokens(clean)
	for i, t := range tokens {
		if !oneOf(t.text, "theorem", "lemma") {
			continue
		}
		if i+1 >= len(tokens) || tokens[i+1].text != "ar_goal_0" {
			return "", "", ErrInvalid
		}
		found := false
		for j := i + 2; j+1 < len(tokens); j++ {
			if tokens[j].text == ":=" && tokens[j+1].text == "by" {
				clean = clean[tokens[j+1].end:]
				found = true
				break
			}
		}
		if !found {
			return "", "", ErrInvalid
		}
		break
	}
	if trimmed := strings.TrimSpace(clean); strings.HasPrefix(trimmed, "by\n") || strings.HasPrefix(trimmed, "by ") {
		clean = trimmed[len("by"):]
	}
	// Remove the model's block margin from every line before the host
	// re-indents the tactic. Trimming only the first line breaks sibling steps.
	first := strings.TrimLeft(clean, " \t\r\n")
	prefix := clean[:len(clean)-len(first)]
	margin := prefix[strings.LastIndexByte(prefix, '\n')+1:]
	clean = strings.TrimSpace(strings.ReplaceAll(first, "\n"+margin, "\n"))
	if !validLeafTactic(clean) {
		return "", "", ErrInvalid
	}
	var bad bool
	body := leanWord.ReplaceAllStringFunc(clean, func(name string) string {
		base, _, _ := strings.Cut(name, ".")
		if generatedName.MatchString(base) {
			if base == "ar_goal_0" {
				bad = true
			} else if orig := m.original[base]; orig != "" {
				return orig + name[len(base):]
			}
			// Unmapped names may be local binders; Lean checks their scope.
		}
		return name
	})
	if bad || !validLeafTactic(body) {
		return "", "", ErrInvalid
	}
	return body, clean, nil
}

var kiminaBlock = regexp.MustCompile("(?ms)^```lean4?\\n(.*?)\\n```[ \\t]*$")

func candidateBodyForFamily(family, text string, m SanitizeMap) (string, string, error) {
	if family == "goedel_v2" {
		return candidateBody(text, m)
	}
	if family != "kimina_v1" || len(text) > 128<<10 || !utf8.ValidString(text) {
		return "", "", ErrInvalid
	}
	// Some tokenizers consume the opening think tag. A closing tag alone
	// still disqualifies everything preceding it, including complete drafts.
	if i := strings.LastIndex(text, "</think>"); i >= 0 {
		text = text[i+len("</think>"):]
	}
	if strings.Contains(text, "<think>") {
		return "", "", ErrInvalid
	}
	blocks := kiminaBlock.FindAllStringSubmatchIndex(text, -1)
	if len(blocks) == 0 {
		return "", "", ErrInvalid
	}
	last := blocks[len(blocks)-1]
	if strings.Contains(text[last[1]:], "```") || strings.Contains(text[last[2]:last[3]], "```") {
		return "", "", ErrInvalid
	}
	block, err := maskLeanComments(text[last[2]:last[3]])
	if err != nil || !matchesKiminaHeader(block, m) {
		return "", "", ErrInvalid
	}
	// The header is now exact. Reuse Goedel's margin normalization, tactic
	// checks and alpha restoration, never any model-provided declaration.
	return candidateBody(block, m)
}

func matchesKiminaHeader(block string, m SanitizeMap) bool {
	block = strings.TrimSpace(block)
	for strings.HasPrefix(block, "import") {
		line, rest, ok := strings.Cut(block, "\n")
		fields := strings.Fields(line)
		if !ok || len(fields) != 2 || fields[0] != "import" || !leanIdentifier.MatchString(fields[1]) ||
			(fields[1] != "Mathlib" && !strings.HasPrefix(fields[1], "Mathlib.")) {
			return false
		}
		block = strings.TrimSpace(rest)
	}
	tokens := scanLeanTokens(block)
	if len(tokens) < 7 || !oneOf(tokens[0].text, "theorem", "lemma") || tokens[1].text != "ar_goal_0" {
		return false
	}
	for i := 2; i+1 < len(tokens); i++ {
		if tokens[i].text == ":=" && tokens[i+1].text == "by" {
			sig, err := leanTokens(block[tokens[1].end:tokens[i+1].end])
			return err == nil && slices.EqualFunc(sig, m.signature, func(t leanToken, want string) bool { return t.text == want })
		}
	}
	return false
}

// Use the same command vocabulary as the source/context scanner. A tactic
// cannot introduce a command even after whitespace, or an attribute on the
// next host declaration. Bare @ (explicit arguments) is still a term token.
func leafCommand(tokens []leanScanToken, i int) bool {
	word := tokens[i].text
	return topLevelCommandStarts[word] || blockedLean[word] || oneOf(word, "#", "declare_syntax_cat", "deriving", "meta") ||
		word == "@" && i+1 < len(tokens) && tokens[i+1].text == "["
}

func validLeafTactic(body string) bool {
	if !nonempty(body) || len(body) > 64<<10 || !utf8.ValidString(body) || strings.ContainsAny(body, "#`\x00\r«»\"") ||
		strings.Contains(body, "--") || strings.Contains(body, "/-") || strings.Contains(body, "-/") {
		return false
	}
	if count, bad := verifier.ScanStaticForbidden(body); count != 0 || len(bad) != 0 {
		return false
	}
	tokens := scanLeanTokens(body)
	for i, tok := range tokens {
		if tok.kind == leanTokenLiteral || leafCommand(tokens, i) || oneOf(tok.text, "where", "run_tac", "exact?", "suggest_tactics") {
			return false
		}
	}
	return true
}

func (p *LeafProver) validatePrompt(family string, prompt ColabPrompt) ([]byte, error) {
	raw, err := novelty.Canonical(prompt)
	if err != nil {
		return nil, err
	}
	problem := p.controller.opts.Problem
	return raw, ValidateOutboundPayloadForFamily(family, prompt, raw, problem.RunID, problem.ProblemID, p.allow, p.hashes)
}

func (ob LeafObligation) branchPath() string { return ".branches/" + ob.BranchID + "/" + ob.SourceFile }

func (ob LeafObligation) pinnedInput(d *PinnedDir) ([]byte, error) {
	prior, err := d.ReadFile(ob.branchPath(), 8<<20)
	if err != nil || digest(prior) != ob.SourceSHA256 {
		return nil, ErrUnsafePath
	}
	holes, err := originalHoles(prior)
	if err != nil || !slices.Contains(holes, holeSpan{ob.HoleStart, ob.HoleEnd}) {
		return nil, ErrInvalid
	}
	return prior, nil
}

// Prove lazily opens the GPU only after the exact first prompt passes. The
// caller supplies a controller-generated call ID, never a model identifier.
// Use a wave-scoped context (or call Start with one before the first leaf).
func (p *LeafProver) Prove(ctx context.Context, o LeafVerifyOptions) (LeafVerifyResult, error) {
	p.mu.Lock()
	defer p.mu.Unlock()
	var zero LeafVerifyResult
	c := p.controller
	if o.Screen.RunRoot != c.opts.RunRoot || o.Obligation.BranchID != o.Screen.BranchID || !o.Obligation.valid() ||
		!oneOf(o.Screen.SolutionPath, "", ".branches/"+o.Screen.BranchID+"/Solution") || !callPattern.MatchString(o.CallID) ||
		o.Budget == nil || !hashes(o.ChallengeSHA256) {
		return zero, ErrInvalid
	}
	if _, err := frozenChallenge(o.Screen.RunRoot, o.ChallengeSHA256); err != nil {
		return zero, err
	}
	d, err := openStage(o.Screen.RunRoot, false)
	if err != nil {
		return zero, err
	}
	_, err = o.Obligation.pinnedInput(d)
	if err = errors.Join(err, d.Close()); err != nil {
		return zero, err
	}
	o.RunID = c.opts.Problem.RunID
	goal, names, err := SanitizeLean(o.Obligation.HeaderSource, p.allow)
	if err != nil {
		return zero, err
	}
	for _, family := range []string{"goedel_v2", "kimina_v1"} {
		if _, err := p.validatePrompt(family, initialPromptForFamily(family, goal)); err != nil {
			return zero, err
		}
	}
	s, err := c.start(ctx, o.CallID)
	if err != nil {
		return zero, err
	}
	family, err := ColabPromptFamily(s.model.HFRepo)
	if err != nil {
		return zero, err
	}
	prompt := initialPromptForFamily(family, goal)
	work, cancel := context.WithCancel(ctx)
	defer cancel()
	defer context.AfterFunc(s.ctx, cancel)()
	o.ModelRepo, o.ModelRevisionSHA, o.GPU, o.EffectiveDtype = s.identity.ModelRepo, s.identity.ModelRevisionSHA, s.identity.GPU, s.identity.EffectiveDtype
	maxRepairs := min(3, s.model.SamplingDefaults.MaxRepairRounds)
	for round := 0; round <= maxRepairs; round++ {
		if err := work.Err(); err != nil {
			return zero, err
		}
		raw, err := p.validatePrompt(family, prompt)
		if err != nil {
			return zero, err
		}
		o.Round = round
		result, proof, diag, err := p.attempt(work, s, o, family, raw, names)
		if err == errGenerationBound {
			// A signed zero-candidate round is an unsolved leaf, not an
			// infrastructure failure or permission to start another round.
			return zero, nil
		}
		if err != nil || result.Receipt.AssembledPassed || round == maxRepairs {
			return result, err
		}
		prompt.repair(feedbackCandidate(proof, p.allow, names), feedbackDiagnostic(diag, p.allow, names))
	}
	return zero, ErrInvalid
}

func (p *LeafProver) attempt(ctx context.Context, s *colabSession, o LeafVerifyOptions, family string, raw []byte, names SanitizeMap) (LeafVerifyResult, string, string, error) {
	s.attemptMu.Lock()
	defer s.attemptMu.Unlock()
	var winner LeafVerifyResult
	if err := s.attemptReady(ctx); err != nil {
		return winner, "", "", err
	}
	ob := o.Obligation
	start := time.Now()
	r := s.identity
	r.Phase, r.TimestampUTC, r.CallID, r.Round = "intent", utcStamp(start), o.CallID, o.Round
	r.BranchID, r.NodeID, r.NodeRevision, r.LeafDecl, r.GoalSHA256 = ob.BranchID, ob.NodeID, ob.NodeRevision, ob.LeafDecl, ob.GoalSHA256
	r.SanitizedOK, r.PromptSHA256, r.WorkerScriptSHA256 = true, digest(raw), ColabWorkerScriptSHA256
	if err := appendColabEgress(s.stage, r); err != nil {
		return winner, "", "", err
	}
	// Every path after the durable intent converges on one signed completion.
	// Cancellation revokes compute and winner publication, not accounting.
	var proof, diagnostic string
	candidates, attemptErr := s.generate(ctx, raw)
	r.CandidatesReturned = len(candidates)
	for i, candidate := range candidates {
		if attemptErr != nil || ctx.Err() != nil {
			break
		}
		body, echo, err := candidateBodyForFamily(family, candidate, names)
		if err != nil {
			r.CandidatesStaticallyRejected++
			continue
		}
		o.CandidateIndex, o.CandidateTactic = i, body
		result, err := p.verify(ctx, o)
		if result.AttemptedCompile {
			r.CandidatesAttemptedCompile++
		}
		if err != nil && !errors.Is(err, ErrLeafRejected) {
			attemptErr = err
			break
		}
		if !result.AttemptedCompile {
			r.CandidatesStaticallyRejected++
		}
		if err == nil && result.Receipt.AssembledPassed {
			winner = result
			break
		}
		if diagnostic == "" {
			for _, diag := range result.Diagnostics {
				if diag.Severity == "error" {
					proof, diagnostic = echo, diag.Message
					break
				}
			}
		}
	}
	if err := s.attemptReady(ctx); err != nil {
		attemptErr = errors.Join(attemptErr, err)
	}
	if attemptErr == nil && winner.Receipt.AssembledPassed {
		var hash string
		hash, attemptErr = s.publishWinner(ctx, o, winner)
		if attemptErr == nil {
			r.CandidatesVerified, r.SelectedCandidateIndex, r.LocalAuditReceiptSHA256 = 1, &winner.Receipt.CandidateIndex, hash
		}
	}
	// Once a receipt is durable it must be referenced even if shutdown starts
	// during the write. Never retry an ambiguous disk/ledger append here.
	r.Phase, r.TimestampUTC, r.ElapsedMS = "complete", utcStamp(time.Now()), time.Since(start).Milliseconds()
	r.EgressEventSHA256 = r.EventDigest()
	if err := commitColabEvent(s.stage, p.controller.opts.Authority, r); err != nil {
		return LeafVerifyResult{}, "", "", errors.Join(attemptErr, err)
	}
	if attemptErr != nil {
		return LeafVerifyResult{}, "", "", attemptErr
	}
	if r.CandidatesVerified != 0 {
		// Only the controller may mutate the branch, after signed commitment.
		if _, err := ob.pinnedInput(s.stage); err != nil {
			return LeafVerifyResult{}, "", "", err
		}
		if err := s.attemptReady(ctx); err != nil {
			return LeafVerifyResult{}, "", "", err
		}
		if err := s.stage.WriteAtomic(ob.branchPath(), winner.AssembledSource); err != nil {
			return LeafVerifyResult{}, "", "", err
		}
	}
	return winner, proof, diagnostic, nil
}

func (s *colabSession) publishWinner(ctx context.Context, o LeafVerifyOptions, winner LeafVerifyResult) (string, error) {
	ob, a := o.Obligation, winner.Receipt
	prior, err := ob.pinnedInput(s.stage)
	if err != nil {
		return "", err
	}
	if !winner.AttemptedCompile || a.RunID != o.RunID || a.CallID != o.CallID || a.Round != o.Round ||
		a.BranchID != ob.BranchID || a.NodeID != ob.NodeID || a.NodeRevision != ob.NodeRevision || a.LeafDecl != ob.LeafDecl ||
		a.GoalSHA256 != ob.GoalSHA256 || a.ModelRepo != o.ModelRepo || a.ModelRevisionSHA != o.ModelRevisionSHA ||
		a.GPU != o.GPU || a.EffectiveDtype != o.EffectiveDtype || winner.InputSHA256 != ob.SourceSHA256 ||
		digest(winner.AssembledSource) != a.AssembledFileSHA256 || a.CandidateSHA256 != digest([]byte(o.CandidateTactic)) ||
		a.CandidateIndex != o.CandidateIndex || a.AssembledFile != ob.SourceFile || !bytes.Equal(spliceLeaf(prior, ob, o.CandidateTactic), winner.AssembledSource) {
		return "", ErrInvalid
	}
	if err := s.attemptReady(ctx); err != nil {
		return "", err
	}
	return publishLeafAudit(s.stage, a)
}
