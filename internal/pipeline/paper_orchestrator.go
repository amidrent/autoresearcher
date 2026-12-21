package pipeline

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"net/http"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/explorer"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/tablecheck"
)

const (
	paperRejected = "FATAL_REJECT"
	paperDrafted  = "DRAFT_READY"
)

type PaperOptions struct {
	RunDir, PolicyPath, VenueProfile, CredentialsEnv string
	MaxRounds                                        int
	StopAfterDraft                                   bool
}

// Outcome is an internal assessment, never permission to publish.
type PaperResult struct {
	RunID               string `json:"run_id"`
	Outcome             string `json:"outcome"`
	Round               int    `json:"round"`
	RejectedAtContour   int    `json:"rejected_at_contour"`
	Waivable            bool   `json:"waivable"`
	DecisionSHA256      string `json:"decision_sha256"`
	OwnerOverrideSHA256 string `json:"owner_override_sha256,omitzero"`
}

func (r PaperResult) ExitCode() int {
	switch r.Outcome {
	case paper.ReadyForArXiv, paperDrafted:
		return 0
	case paperRejected:
		return 3
	case paper.ArchiveOnly:
		return 4
	}
	return 2
}

type paperServices struct {
	actor     paperActor
	tools     paper.ToolOptions
	transport http.RoundTripper
	interrupt func(string) error
}

type paperFactory struct {
	*pcHistory
	ctx                                context.Context
	opts                               PaperOptions
	trust                              string
	invoke                             paperActor
	tools                              paper.ToolOptions
	aroMetrics                         *tablecheck.Metrics
	bib                                paper.BibOptions
	interrupt                          func(string) error
	profileHash, sourcesHash, modeHash string
	mode                               paper.ModeDecision
	round, attempt                     int
	prior                              [4]priorAssessment
	q                                  *roundReplay
}

func (p *paperFactory) transition(point string) error {
	if p.interrupt != nil {
		if err := p.interrupt(point); err != nil {
			return err
		}
	}
	return p.ctx.Err()
}

func (p *paperFactory) sign(domain novelty.V3Domain, payload any) ([]byte, error) {
	return novelty.SignV3(p.trust, p.policy, domain, payload)
}

func (p *paperFactory) check(stage int) error {
	_, err := Check(p.ctx, CheckOptions{RunDir: p.opts.RunDir, PolicyPath: p.opts.PolicyPath, ThroughStage: stage})
	return err
}

// A fresh live Stage 5 check is unconditional, including on a terminal
// restart or a signing request. Nothing under the run is written before it.
func openPaper(ctx context.Context, opts PaperOptions, create bool) (*paperFactory, func(), error) {
	if opts.MaxRounds == 0 {
		opts.MaxRounds = 3
	}
	if opts.MaxRounds < 1 || opts.MaxRounds > 3 {
		return nil, nil, errors.New("--max-rounds must be 1..3")
	}
	if opts.VenueProfile != "" {
		if _, err := paper.LookupVenueProfile(opts.VenueProfile); err != nil {
			return nil, nil, err
		}
	}
	p := &paperFactory{ctx: ctx, opts: opts}
	root, err := openDir(opts.RunDir)
	if err != nil {
		return nil, nil, err
	}
	// Don't create even a lock file in an inadmissible pre-v4 run.
	// A live v4 generation already owns the permanent lock.
	if !present(root, proofDir+"/.run_mutation.lock") {
		if err := p.check(5); err != nil {
			root.Close()
			return nil, nil, fmt.Errorf("stage 5 preflight: %w", err)
		}
	}
	lease, err := proof.AcquireRunMutationShared(root.Name())
	if err != nil {
		root.Close()
		return nil, nil, fmt.Errorf("stage 5 proof lease: %w", err)
	}
	// Hold through Stage 6 creation and all retries, including owner signing.
	release := func() { lease.Close(); root.Close() }
	if err := p.check(5); err != nil {
		release()
		return nil, nil, fmt.Errorf("stage 5 preflight: %w", err)
	}
	r := &run{root: root, policyPath: opts.PolicyPath}
	p.pcHistory = &pcHistory{run: r, sessions: map[string]bool{}}
	p.opts.RunDir = root.Name()
	if err := p.initialize(); err != nil {
		release()
		return nil, nil, err
	}
	// Only paper-run may create Stage 6. Signing locks an existing directory.
	if create {
		if err := paperMkdir(root, "06_paper"); err != nil {
			release()
			return nil, nil, err
		}
	}
	unlock, err := lockPaper(root)
	if err != nil {
		release()
		return nil, nil, err
	}
	close := func() { unlock(); release() }
	if p.opts.VenueProfile == "" {
		p.opts.VenueProfile = "math-optimization"
		if present(root, modePath) {
			env, _, err := readJSON[paper.ModeDecisionEnvelope](root, modePath)
			if err != nil || !novelty.VerifyV3(p.policy, novelty.V3ModeDecision, env.Decision, env.Signature) {
				close()
				return nil, nil, errors.New("invalid persisted venue decision")
			}
			p.opts.VenueProfile = env.Decision.VenueProfile
		}
	}
	return p, close, nil
}

func (p *paperFactory) initialize() error {
	policy, err := filepath.Abs(p.policyPath)
	if err != nil {
		return err
	}
	p.trust = filepath.Dir(policy)
	for _, path := range []string{p.trust, p.opts.CredentialsEnv} {
		if path == "" {
			continue
		}
		abs, err := filepath.Abs(path)
		rel, relErr := filepath.Rel(p.root.Name(), abs)
		if err != nil || relErr != nil || filepath.IsLocal(rel) {
			return errors.New("paper trust material must be outside the run")
		}
	}
	for _, check := range []func() error{p.intake, p.proof, p.audit, p.inventoryProof} {
		if err := check(); err != nil {
			return err
		}
	}
	available := 0
	contributors := p.contributingFamilies()
	for family := range p.policy.RedTeamPubs {
		if !slices.Contains(contributors, family) {
			available++
		}
	}
	if available < 2 {
		return errors.New("PC family independence requires two trusted non-contributing families")
	}
	sources, err := document(p.root, admission.ExtractsPath, maxSource)
	if err != nil {
		return err
	}
	profile, err := novelty.Canonical(p.profile)
	p.profileHash, p.sourcesHash = digest(profile), digest(sources)
	return err
}

// PaperRun never accepts a command, transport, private key or model from a
// manuscript or the CLI. Test dependencies are package-private and per call.
func PaperRun(ctx context.Context, opts PaperOptions) (PaperResult, error) {
	return executePaper(ctx, opts, paperServices{})
}

func executePaper(ctx context.Context, opts PaperOptions, services paperServices) (PaperResult, error) {
	p, release, err := openPaper(ctx, opts, true)
	if err != nil {
		return PaperResult{}, err
	}
	defer release()
	p.invoke, p.interrupt, p.tools = services.actor, services.interrupt, services.tools
	if p.invoke == nil {
		p.invoke = installedPaperActor(p.trust)
	}
	p.tools.TrustDir = p.trust
	p.bib.Transport = services.transport
	p.bib.Credentials, err = novelty.LoadRegistryCredentials(opts.CredentialsEnv)
	if err != nil {
		return PaperResult{}, err
	}
	for _, dir := range []string{roundsDir, decisionsDir} {
		if err := paperMkdir(p.root, dir); err != nil {
			return PaperResult{}, err
		}
	}
	if err := p.restore(true); err != nil {
		return PaperResult{}, err
	}
	if err := p.prepareProfile(); err != nil {
		return PaperResult{}, err
	}
	for p.round <= p.opts.MaxRounds {
		if err := p.beginRound(); err != nil {
			return PaperResult{}, fmt.Errorf("round %d: %w", p.round, err)
		}
		result, err := p.contours()
		if err != nil {
			return PaperResult{}, fmt.Errorf("round %d: %w", p.round, err)
		}
		if result.Outcome != "" {
			return result, nil
		}
		if err := p.q.complete(); err != nil {
			return PaperResult{}, err
		}
		p.remember(p.q)
		p.round++
		p.q, p.attempt = nil, 0
	}
	return PaperResult{}, errors.New("paper round budget exceeded")
}

func (p *paperFactory) prepareProfile() error {
	if present(p.root, profilePath) {
		b, err := document(p.root, profilePath, maxSource)
		if err != nil || digest(b) != p.profileHash {
			return errors.New("changed proof profile")
		}
		return nil
	}
	if present(p.root, modePath) || present(p.root, buildPath) || p.previous != nil {
		return errors.New("missing original proof profile")
	}
	return p.storeJSON(profilePath, p.profile, true)
}

func (p *paperFactory) preflight() error {
	if p.policy.RequireOpenAlexKey && p.bib.Credentials.OpenAlexKey() == "" {
		return errors.New("paper bibliography requires --credentials-env with OpenAlex credentials")
	}
	lookup := p.tools.LookPath
	if lookup == nil {
		lookup = exec.LookPath
	}
	for _, bin := range []string{"bwrap", "pdflatex", "bibtex", "chktex", "pdfimages", "pdfinfo", "pdftotext", "pdftoppm"} {
		if path, err := lookup(bin); err != nil || path == "" {
			return fmt.Errorf("%w: %s", paper.ErrMissingTool, bin)
		}
	}
	return nil
}

func (p *paperFactory) beginRound() error {
	dir := roundDir(p.round)
	if err := paperMkdir(p.root, strings.TrimSuffix(dir, "/")); err != nil {
		return err
	}
	attempts, err := countPaperSeries(p.root, dir, "c0_attempt_", "c0_attempt_%d.json", 3)
	if err != nil {
		return err
	}
	steps, err := countPaperSeries(p.root, dir, "checkpoint_", "checkpoint_%02d.json", 6)
	if err != nil {
		return err
	}
	if attempts == 0 {
		entries, err := fs.ReadDir(p.root.FS(), strings.TrimSuffix(dir, "/"))
		if err != nil || len(entries) != 0 || p.next < len(p.decisions) || p.previous == nil && (present(p.root, buildPath) || present(p.root, contour0Path)) {
			return errors.New("missing durable C0 attempts or unrelated build")
		}
		if err := p.preflight(); err != nil {
			return err
		}
	}
	if err := p.prepareMode(attempts != 0); err != nil {
		return err
	}
	s, err := p.mechanical(attempts, steps)
	if err != nil {
		return err
	}
	p.bindingsV2 = s.bindings
	if p.previous != nil {
		delta, err := p.previous.rebuttal(s)
		if err != nil {
			return err
		}
		p.bindingsV2.PriorRoundReceiptSHA256 = p.previous.receiptHash
		p.bindingsV2.PriorRebuttalDeltaSHA256 = delta
	}
	// An active revision is not a sealed terminal verdict, even at the
	// budget limit. Let revise commit exhaustion after reconciliation.
	p.sealed = &sealedPaper{receipt: paper.Contour0Receipt{Round: p.opts.MaxRounds + 1}}
	q := &roundReplay{pcHistory: p.pcHistory, build: s, steps: steps, files: map[string]bool{}}
	if s.attempt.Status != paper.C0NonwaivableFatal {
		q.files["snapshot"] = true
	}
	for i := 1; i <= p.attempt; i++ {
		q.files[fmt.Sprintf("c0_attempt_%d.json", i)] = true
	}
	p.q = q
	return nil
}

func (p *paperFactory) attemptFile(a int) string {
	return fmt.Sprintf("%sc0_attempt_%d.json", roundDir(p.round), a)
}

func (p *paperFactory) stagedDraft(a int) string {
	return fmt.Sprintf("%s.draft-r%d-a%d", paperDir, p.round, a)
}

func (p *paperFactory) attempts(count int) (paper.Contour0AttemptReceipt, string, error) {
	var last paper.Contour0AttemptReceipt
	var prev string
	for i := 1; i <= count; i++ {
		a, hash, err := readJSON[paper.Contour0AttemptReceipt](p.root, p.attemptFile(i))
		status, statusErr := attemptStatus(a)
		if err != nil || statusErr != nil || a.Status != status || a.SchemaVersion != paper.Contour0AttemptSchema ||
			a.RunID != p.problem.RunID || a.Round != p.round || a.Attempt != i || a.PrevAttemptSHA256 != prev ||
			last.Status == paper.C0Pass || !novelty.VerifyV3(p.policy, novelty.V3Contour0Receipt, a, a.Signature) {
			return last, prev, errors.New("invalid signed attempt history")
		}
		if a.InputSHA256[auditPath] != p.profile.AuditReceiptSHA256 || a.InputSHA256[admission.ExtractsPath] != p.sourcesHash ||
			a.InputSHA256[profilePath] != p.profileHash || a.InputSHA256[modePath] != p.modeHash || a.InputSHA256[texPath] == "" || a.InputSHA256[claimsPath] == "" {
			return last, prev, errors.New("changed frozen attempt inputs")
		}
		last, prev = a, hash
	}
	return last, prev, nil
}

func (p *paperFactory) checkAttemptInputs(a paper.Contour0AttemptReceipt) ([]paper.FigureInput, error) {
	figures := []paper.FigureInput{}
	for _, name := range slices.Sorted(maps.Keys(a.InputSHA256)) {
		b, err := document(p.root, name, maxSource)
		if err != nil || digest(b) != a.InputSHA256[name] {
			return nil, fmt.Errorf("stale C0 attempt input: %s", name)
		}
		if rel, ok := strings.CutPrefix(name, paperDir); ok && vectorPath.MatchString(rel) {
			figures = append(figures, paper.FigureInput{Path: name, SHA256: digest(b)})
		}
	}
	return figures, nil
}

var stage3Producer = regexp.MustCompile(`(?m)^% ar-stage3-producer: ([a-zA-Z0-9_.-]+)\r?$`)

func paperTables(tex []byte, prob admission.Problem) []paper.TableCheckV2 {
	labels, _ := tablecheck.TableLabels(string(tex)) // mechanical gate diagnoses malformed tables
	checks := []paper.TableCheckV2{}
	producer := stage3Producer.FindAllSubmatch(tex, 2)
	for _, label := range labels {
		c := paper.TableCheckV2{Label: label, Authority: paper.BuiltinGo}
		switch label {
		case tablecheck.AroBenchLabel:
			if isAroBenchProblem(prob) {
				c.Authority, c.Producer = paper.AroBenchOracle, tablecheck.AroBenchProducer
				c.ProducerScript, c.ScriptSHA256 = paper.AroBenchScript, paper.AroBenchScriptSHA256
			}
		case "tab:pep":
			c.Producer = "star-convex"
		case "tab:phase", "tab:transition", "tab:separation":
			c.Producer = "bsu-t1-noisy-adr"
		default:
			if len(producer) == 1 {
				c.Authority, c.Producer, c.ProducerScript = paper.Stage3FalsifyOracle, string(producer[0][1]), admission.ScriptPath
			}
		}
		checks = append(checks, c)
	}
	return checks
}

func (p *paperFactory) runMechanics(figures []paper.FigureInput) (paper.MechanicalResult, error) {
	tex, err := document(p.root, texPath, maxSource)
	if err != nil {
		return paper.MechanicalResult{}, err
	}
	if err := p.state("contour0"); err != nil {
		return paper.MechanicalResult{}, err
	}
	return paper.RunMechanicalChecks(p.ctx, p.root, paper.MechanicalOptions{RunID: p.problem.RunID, Round: p.round, Attempt: p.attempt,
		VenueProfile: p.opts.VenueProfile, FigureInputs: figures, TableChecks: paperTables(tex, p.problem), SweepPub: p.policy.SweepPub, Bib: p.bib, Tools: p.tools,
		CitationsTraceSHA256: p.bindingsV2.CitationsTraceSHA256})
}

func (p *paperFactory) mechanical(count, steps int) (*sealedPaper, error) {
	a, hash, err := p.attempts(count)
	if err != nil {
		return nil, err
	}
	p.attempt = count
	// A crash immediately after publishing the signed attempt can strand
	// its obsolete staging copy. Never use that copy as retry evidence.
	if count > 0 && present(p.root, p.stagedDraft(count)) {
		if _, err := inspect(p.root, p.stagedDraft(count)); err != nil {
			return nil, err
		}
		if err := p.root.Remove(p.stagedDraft(count)); err != nil {
			return nil, err
		}
	}
	if count != 0 && (a.Status == paper.C0Pass || count == 3) {
		return p.resumeMechanics(a, hash, steps)
	}
	if steps != 0 || present(p.root, roundDir(p.round)+"snapshot") || p.next < len(p.decisions) {
		return nil, errors.New("C0 attempt history truncated after checkpoint")
	}
	if count > 0 {
		if err := p.preflight(); err != nil {
			return nil, err
		}
	}
	for p.attempt < 3 {
		p.attempt++
		var repair *paper.Contour0AttemptReceipt
		if p.attempt > 1 {
			repair = &a
		}
		pending := p.stagedDraft(p.attempt)
		figures, err := p.draft(repair, pending)
		if err != nil {
			return nil, err
		}
		m, err := p.runMechanics(figures)
		if err != nil {
			return nil, err
		}
		a = m.Attempt
		if a.Signature, err = p.sign(novelty.V3Contour0Receipt, a); err != nil {
			return nil, err
		}
		if err := p.storeJSON(p.attemptFile(p.attempt), a, true); err != nil {
			return nil, err
		}
		if err := p.root.Remove(pending); err != nil {
			return nil, err
		}
		if m.CanSeal() {
			return p.seal(m)
		}
	}
	a, hash, err = p.attempts(3)
	if err != nil {
		return nil, err
	}
	return p.resumeMechanics(a, hash, 0)
}

func (p *paperFactory) resumeMechanics(a paper.Contour0AttemptReceipt, hash string, steps int) (*sealedPaper, error) {
	figures, err := p.checkAttemptInputs(a)
	if err != nil {
		return nil, err
	}
	dir := roundDir(p.round)
	if a.Status == paper.C0NonwaivableFatal {
		if present(p.root, dir+"snapshot") {
			return nil, errors.New("unexpected snapshot after nonwaivable mechanical failure")
		}
		tex, err := document(p.root, texPath, maxSource)
		return &sealedPaper{attempt: a, tex: tex, meta: paper.BuildMetaV2{PaperTeXSHA256: digest(tex)},
			receipt: paper.Contour0Receipt{Round: p.round, C0AttemptSHA256: hash, C0Status: a.Status}}, err
	}
	if present(p.root, contour0Path) {
		env, _, err := readJSON[paper.Contour0Envelope](p.root, contour0Path)
		if err != nil || !novelty.VerifyV3(p.policy, novelty.V3Contour0Receipt, env.Receipt, env.Signature) {
			return nil, errors.New("invalid existing Contour 0 receipt")
		}
		if env.Receipt.Round == p.round {
			return p.liveBuild(steps)
		}
		if p.previous == nil || env.Receipt.Round != p.round-1 {
			return nil, errors.New("unrelated Contour 0 receipt")
		}
	}
	if steps != 0 || present(p.root, dir+"snapshot") {
		return nil, errors.New("missing sealed Contour 0 receipt")
	}
	// SealBuildMeta deliberately accepts only a private MechanicalResult.
	// A crash between the signed attempt and seal requires a fresh replay
	// of the SAME inputs, never another paid draft or another attempt slot.
	if err := p.preflight(); err != nil {
		return nil, err
	}
	m, err := p.runMechanics(figures)
	if err != nil {
		return nil, err
	}
	if !m.CanSeal() || !novelty.VerifyV3(p.policy, novelty.V3Contour0Receipt, m.Attempt, a.Signature) {
		return nil, errors.New("mechanical replay differs from the signed attempt")
	}
	return p.seal(m)
}

func (p *paperFactory) seal(m paper.MechanicalResult) (*sealedPaper, error) {
	if _, err := explorer.GenerateRun(p.opts.RunDir, draftPath, ""); err != nil {
		return nil, err
	}
	raw, err := document(p.root, draftPath, 128<<20)
	if err != nil {
		return nil, err
	}
	// The public viewer omits an empty optional hash; Stage 6 requires an
	// explicit empty binding. Add it to the data object before sealing only.
	bindings := paper.ReviewBindingsV2{AuditReceiptSHA256: p.profile.AuditReceiptSHA256, ChallengeSHA256: p.problem.ChallengeSHA256}
	if checkExplorer(raw, bindings, "") != nil {
		const start = `<script>const data = {`
		raw = bytes.Replace(raw, []byte(start), []byte(start+`"statement_audit_sha256":"",`), 1)
		if err := checkExplorer(raw, bindings, ""); err != nil {
			return nil, err
		}
		if err := p.store(draftPath, raw, false); err != nil {
			return nil, err
		}
	}
	if err := p.transition("before:" + buildPath); err != nil {
		return nil, err
	}
	_, receipt, err := paper.SealBuildMeta(p.root, m, digest(raw))
	if err != nil {
		return nil, err
	}
	if err := p.transition("after:" + buildPath); err != nil {
		return nil, err
	}
	if err := p.check(5); err != nil {
		return nil, err
	}
	sig, err := p.sign(novelty.V3Contour0Receipt, receipt)
	if err != nil {
		return nil, err
	}
	if err := p.storeJSON(contour0Path, paper.Contour0Envelope{Receipt: receipt, Signature: sig}, false); err != nil {
		return nil, err
	}
	return p.liveBuild(0)
}

func (p *paperFactory) liveBuild(steps int) (*sealedPaper, error) {
	raw, err := document(p.root, buildPath, maxDocument)
	if err != nil {
		return nil, err
	}
	s, err := p.loadSealed(paperDir, raw)
	if err != nil {
		return nil, err
	}
	if s.receipt.Round != p.round || s.meta.SourceExtractsSHA256 != p.sourcesHash || s.meta.ModeDecisionSHA256 != p.modeHash || s.meta.VenueProfile != p.opts.VenueProfile {
		return nil, errors.New("stale Stage 6 build")
	}
	if steps > 0 && !present(p.root, roundDir(p.round)+"snapshot") {
		return nil, errors.New("missing checkpointed snapshot")
	}
	if err := p.snapshot(s); err != nil {
		return nil, err
	}
	return s, nil
}

func (p *paperFactory) contours() (PaperResult, error) {
	var zero PaperResult
	q := p.q
	switch q.build.attempt.Status {
	case paper.C0NonwaivableFatal:
		return p.reject(0, "c0_nonwaivable_reject", false)
	case paper.C0WaivableFatal:
		if result, err := p.pause(0); err != nil || result.Outcome != "" {
			return result, err
		}
	case paper.C0Pass:
		if err := p.checkpoint(0, "c0_pass", ""); err != nil {
			return zero, err
		}
	default:
		return zero, errors.New("unknown mechanical outcome")
	}
	// WAIVABLE_FATAL cannot pass the independent Stage 6 verifier until
	// its owner waiver exists. No review can run before this check.
	if err := p.check(6); err != nil {
		return zero, err
	}
	q.evidence.EffectivePass[0] = true
	if p.opts.StopAfterDraft && q.steps == q.sequence && !present(p.root, roundDir(p.round)+contours[1].review) {
		b, err := document(p.root, draftPath, 128<<20)
		if err != nil || digest(b) != q.build.meta.ExplorerDraftSHA256 {
			return zero, errors.New("stale explorer draft")
		}
		if err := p.store(htmlPath, b, false); err != nil {
			return zero, err
		}
		return p.result(paperDrafted, "")
	}
	return p.formalist()
}

func (p *paperFactory) formalist() (PaperResult, error) {
	var zero PaperResult
	q := p.q
	if _, err := p.review(1); err != nil {
		return zero, err
	}
	if q.reviews[1].env.Verdict != "APPROVE" {
		return p.revise(1, false)
	}
	if err := p.checkpoint(1, "c1_pass", ""); err != nil {
		return zero, err
	}
	q.evidence.EffectivePass[1] = true
	return p.mathematician()
}

func (p *paperFactory) mathematician() (PaperResult, error) {
	var zero PaperResult
	q := p.q
	if _, err := p.review(2); err != nil {
		return zero, err
	}
	q.evidence.AStar = q.reviews[2].astar
	switch q.evidence.AStar.Verdict {
	case paper.ReadyForArXiv:
		if err := p.checkpoint(2, "c2_pass", ""); err != nil {
			return zero, err
		}
	case paper.ArchiveOnly:
		return p.accept(2, "c2_archive", paper.ArchiveOnly)
	case "REVISE":
		return p.revise(2, false)
	case paperRejected:
		for _, f := range q.evidence.AStar.Findings {
			if (f.Severity == "FATAL" || f.Severity == "MAJOR") && !slices.Contains([]string{"significance", "novelty", "visual"}, f.Category) {
				return p.reject(2, "c2_nonwaivable_reject", false)
			}
		}
		if result, err := p.pause(2); err != nil || result.Outcome != "" {
			return result, err
		}
	default:
		return zero, errors.New("unknown A* outcome")
	}
	q.evidence.EffectivePass[2] = true
	return p.editor()
}

func (p *paperFactory) editor() (PaperResult, error) {
	var zero PaperResult
	q := p.q
	illegal, err := p.review(3)
	if err != nil {
		return zero, err
	}
	q.evidence.Editor = q.reviews[3].editor
	switch q.evidence.Editor.Verdict {
	case "APPROVE":
		return p.accept(3, "c3_approve", paper.ReadyForArXiv)
	case "DOWNGRADE_MODE":
		if illegal {
			return p.reject(3, "c3_invalid_downgrade", false)
		}
		return p.revise(3, true)
	case "REVISE":
		return p.revise(3, false)
	}
	return zero, errors.New("unknown editorial outcome")
}

func (p *paperFactory) revise(c int, downgrade bool) (PaperResult, error) {
	q := p.q
	exhausted := fmt.Sprintf("c%d_exhausted", c)
	last := p.round == p.opts.MaxRounds
	if q.sequence < q.steps {
		// An already committed exhaustion cannot be undone by changing the
		// CLI budget. checkpoint() authenticates the exact expected event.
		cp, _, err := readJSON[paper.RoundCheckpoint](p.root, fmt.Sprintf("%scheckpoint_%02d.json", roundDir(p.round), q.sequence+1))
		if err != nil {
			return PaperResult{}, err
		}
		last = last || cp.Event == exhausted
	}
	if last {
		// A terminal owner override cannot waive inherited findings.
		waivable := c == 3 && !slices.ContainsFunc(q.reviews[3].resolutions, func(r paper.PriorFindingResolution) bool {
			return r.Status == paper.Open || r.Status == paper.Regressed
		})
		return p.reject(c, exhausted, waivable)
	}
	event, action := fmt.Sprintf("c%d_revise", c), "rebuttal"
	if downgrade {
		event, action = "c3_downgrade", "downgrade_redraft"
	}
	if err := p.checkpoint(c, event, ""); err != nil {
		return PaperResult{}, err
	}
	if err := p.closeRound(c, action); err != nil {
		return PaperResult{}, err
	}
	return PaperResult{}, p.state(action)
}

func (p *paperFactory) reject(c int, event string, waivable bool) (PaperResult, error) {
	if err := p.checkpoint(c, event, ""); err != nil {
		return PaperResult{}, err
	}
	if err := p.closeRound(c, "terminal"); err != nil {
		return PaperResult{}, err
	}
	d, err := p.decide(c, paperRejected, waivable, nil, "")
	if err != nil {
		return PaperResult{}, err
	}
	return p.rejectionResult(c, d)
}

func (p *paperFactory) pause(c int) (PaperResult, error) {
	var zero PaperResult
	q := p.q
	if err := p.checkpoint(c, fmt.Sprintf("c%d_waivable_pause", c), ""); err != nil {
		return zero, err
	}
	d, err := p.decide(c, paperRejected, true, nil, "")
	if err != nil {
		return zero, err
	}
	waiver := fmt.Sprintf("c%d_waiver.json", c)
	if !present(p.root, roundDir(p.round)+waiver) {
		return p.rejectionResult(c, d)
	}
	target, outcome := q.build.receipt.C0AttemptSHA256, paper.AdvanceToPC
	if c == 2 {
		target, outcome = q.reviews[2].hash, paper.AdvanceToContour3
	}
	hash, err := p.checkWaiver(q.build, d.value, q.evidence, target, outcome)
	if err != nil {
		return zero, err
	}
	if err := p.checkpoint(c, fmt.Sprintf("c%d_waived_advance", c), hash); err != nil {
		return zero, err
	}
	q.files[waiver], p.authorization = true, hash
	for id, f := range p.open[c] {
		f.waiver = hash
		p.open[c][id] = f
	}
	return zero, nil
}

func (p *paperFactory) rejectionResult(c int, d signedDecision) (PaperResult, error) {
	if !present(p.root, ownerOverridePath) {
		return p.result(paperRejected, "")
	}
	var zero PaperResult
	q := p.q
	hash, err := p.checkWaiver(q.build, d.value, q.evidence, d.hash, "")
	if err != nil {
		return zero, err
	}
	env, actual, err := readJSON[paper.OwnerOverrideEnvelope](p.root, ownerOverridePath)
	if err != nil || actual != hash {
		return zero, errors.New("changed terminal override")
	}
	if p.next != len(p.decisions) || q.sequence != q.steps {
		return zero, errors.New("owner override does not target the last decision")
	}
	if _, _, err := p.promote(c, false); err != nil {
		return zero, err
	}
	if c == 2 {
		if err := p.closeRound(c, "terminal"); err != nil {
			return zero, err
		}
	}
	return p.result(env.Override.TargetOutcome, hash)
}

func (p *paperFactory) accept(c int, event, outcome string) (PaperResult, error) {
	var zero PaperResult
	if present(p.root, ownerOverridePath) {
		return zero, errors.New("unexpected terminal owner override")
	}
	if err := p.checkpoint(c, event, ""); err != nil {
		return zero, err
	}
	promoted, html, err := p.promote(c, p.next < len(p.decisions))
	if err != nil {
		return zero, err
	}
	if err := p.closeRound(c, "terminal"); err != nil {
		return zero, err
	}
	if _, err := p.decide(c, outcome, false, promoted, html); err != nil {
		return zero, err
	}
	return p.result(outcome, "")
}

func (p *paperFactory) promote(last int, committed bool) (map[string]string, string, error) {
	q, dir := p.q, roundDir(p.round)
	inventory := map[string]string{}
	for i := 1; i <= last; i++ {
		v, spec := q.reviews[i], contours[i]
		inventory[spec.review], inventory[spec.report], inventory[spec.structured] = v.hash, v.env.ReportSHA256, v.env.StructuredOutputSHA256
	}
	for name, hash := range inventory {
		b, err := document(p.root, dir+name, maxDocument)
		if err != nil || digest(b) != hash {
			return nil, "", fmt.Errorf("review changed before promotion: %s", name)
		}
	}
	// The audited index precedes every promotion. On a partial commit or
	// terminal override restart, verify the existing index and prefix; do
	// not regenerate either over a possible post-review substitution.
	ordered := slices.Sorted(maps.Keys(inventory))
	written := 0
	for i, name := range ordered {
		if present(p.root, refDir+name) {
			if i != written {
				return nil, "", errors.New("gap in promoted review inventory")
			}
			written++
		}
	}
	if !committed && written == 0 {
		if err := p.transition("before:" + htmlPath); err != nil {
			return nil, "", err
		}
		if _, err := explorer.GenerateRun(p.opts.RunDir, htmlPath, dir+contours[1].structured); err != nil {
			return nil, "", err
		}
		if err := p.transition("after:" + htmlPath); err != nil {
			return nil, "", err
		}
	}
	if !committed {
		for _, name := range ordered {
			b, err := document(p.root, dir+name, maxDocument)
			if err != nil || digest(b) != inventory[name] {
				return nil, "", errors.New("changed promotion inventory")
			}
			if err := p.once(refDir+name, b); err != nil {
				return nil, "", err
			}
		}
	}
	if err := q.promoted(last, nil); err != nil {
		return nil, "", err
	}
	if committed {
		if _, ok := p.decisions[p.next].value.PromotedSHA256["DEFENSE_RU.md"]; ok {
			inventory["DEFENSE_RU.md"] = q.build.meta.DefenseRUSHA256
		}
	}
	html, err := document(p.root, htmlPath, 128<<20)
	return inventory, digest(html), err
}

func (p *paperFactory) result(outcome, override string) (PaperResult, error) {
	q := p.q
	result := PaperResult{RunID: p.problem.RunID, Round: p.round, Outcome: outcome, RejectedAtContour: -1, OwnerOverrideSHA256: override}
	if q.sequence != q.steps || p.next != len(p.decisions) {
		return PaperResult{}, errors.New("unconsumed checkpoints or decisions")
	}
	entries, err := fs.ReadDir(p.root.FS(), strings.TrimSuffix(roundDir(p.round), "/"))
	if err != nil {
		return PaperResult{}, err
	}
	for _, entry := range entries {
		if !q.files[entry.Name()] {
			return PaperResult{}, fmt.Errorf("unexecuted or unexpected round artifact: %s", entry.Name())
		}
	}
	if outcome != paperDrafted {
		d := p.decisions[p.next-1]
		result.DecisionSHA256 = d.hash
		if outcome == paperRejected {
			result.RejectedAtContour, result.Waivable = d.value.RejectedAtContour, d.value.Waivable
		} else if err := p.check(7); err != nil {
			return PaperResult{}, err
		}
	}
	if err := p.state(outcome); err != nil {
		return PaperResult{}, err
	}
	return result, nil
}
