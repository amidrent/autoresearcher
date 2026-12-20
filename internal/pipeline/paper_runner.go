package pipeline

import (
	"bytes"
	"context"
	"encoding/json/jsontext"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"syscall"
	"time"
	"unicode/utf8"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
)

const (
	routerRole    = -1
	drafterRole   = 0 // includes mechanical repairs and rebuttals
	pcOutputLimit = 2 << 20
	pcInputLimit  = 256 << 20
)

type paperRequest struct {
	Task     string            `json:"task"`
	Evidence map[string][]byte `json:"evidence"`
	Bindings any               `json:"bindings"`
}

type paperResponse struct {
	Envelope   jsontext.Value `json:"envelope"`
	Report     string         `json:"report"`
	Structured string         `json:"structured"`
}

type draftResponse struct {
	Files map[string][]byte `json:"files"`
}

type paperActor func(context.Context, string, string, paperRequest) ([]byte, error)

func paperShim(trust, role, family string) (string, error) {
	if !slices.Contains([]string{"router", "drafter", "formalist", "a_star", "editor"}, role) ||
		!slices.Contains([]string{"google", "openai", "anthropic", "deepseek"}, family) {
		return "", errors.New("invalid PC route")
	}
	dir := filepath.Join(trust, "runners")
	name := filepath.Join(dir, "pc-"+role+"-"+family)
	for _, path := range []string{trust, dir, name} {
		st, err := os.Lstat(path)
		if errors.Is(err, fs.ErrNotExist) {
			return "", errors.New("missing PC runners; upgrade external trust with trust-init")
		}
		if err != nil || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) ||
			(path == name && (!regular(st) || st.Mode() != 0700)) || (path != name && st.Mode() != os.ModeDir|0700) {
			return "", fmt.Errorf("missing or unsafe installed PC shim: %s/%s", role, family)
		}
	}
	return name, nil
}

type paperOutput struct{ buf bytes.Buffer }

func (o *paperOutput) Write(b []byte) (int, error) {
	if o.buf.Len()+len(b) > pcOutputLimit {
		return 0, errors.New("oversized PC runner response")
	}
	return o.buf.Write(b)
}

var paperFailureLine = regexp.MustCompile(`^paper transport failed(?:: [a-z0-9-]+)?$`)

type paperStderr struct {
	buf      [256]byte
	n        int
	overflow bool
}

func (s *paperStderr) Write(p []byte) (int, error) {
	// Drain the pipe, but never accept a valid-looking prefix of a longer diagnostic.
	n := copy(s.buf[s.n:], p)
	s.n += n
	s.overflow = s.overflow || n != len(p)
	return len(p), nil
}

func installedPaperActor(trust string) paperActor {
	return func(ctx context.Context, role, family string, req paperRequest) ([]byte, error) {
		shim, err := paperShim(trust, role, family)
		if err != nil {
			return nil, err
		}
		raw, err := novelty.Canonical(req)
		if err != nil || len(raw) > pcInputLimit {
			return nil, errors.New("invalid or oversized PC evidence")
		}
		ctx, cancel := context.WithTimeout(ctx, 17*time.Minute)
		defer cancel()
		cmd := exec.CommandContext(ctx, shim)
		// The installed transport owns hc-space, keep --off and kill/rm in
		// finally. Give its SIGTERM handler time to retire the tab on cancel.
		cmd.Cancel = func() error { return cmd.Process.Signal(syscall.SIGTERM) }
		cmd.WaitDelay = 30 * time.Second
		cmd.Env = []string{"PATH=/usr/local/bin:/usr/bin:/bin", "LANG=C.UTF-8", "HOME=" + os.Getenv("HOME")}
		cmd.Dir = trust
		var out paperOutput
		var stderr paperStderr
		cmd.Stdin, cmd.Stdout, cmd.Stderr = bytes.NewReader(raw), &out, &stderr
		if err := cmd.Run(); err != nil {
			if line := strings.TrimSpace(string(stderr.buf[:stderr.n])); !stderr.overflow && paperFailureLine.MatchString(line) {
				err = fmt.Errorf("%w: %s", err, line)
			}
			return nil, fmt.Errorf("PC transport failed for %s/%s: %w", role, family, err)
		}
		return out.buf.Bytes(), nil
	}
}

func (p *paperFactory) primaryPCFamily() string {
	excluded := p.contributingFamilies()
	eligible := func(f string) bool {
		return f != "" && p.policy.RedTeamPubs[f] != nil && !slices.Contains(excluded, f)
	}
	available := 0
	for family := range p.policy.RedTeamPubs {
		if eligible(family) {
			available++
		}
	}
	if available < 2 {
		return ""
	}
	if eligible(p.problem.ReviewerFamily) {
		return p.problem.ReviewerFamily
	}
	// Reserve the requested referee for C2 when replacing a contributor.
	for _, reserve := range []bool{true, false} {
		for _, f := range []string{"deepseek", "google", "openai", "anthropic"} {
			if eligible(f) && (!reserve || f != p.problem.RefereeFamily) {
				return f
			}
		}
	}
	return ""
}

func (p *paperFactory) actor(c int) (string, string) {
	switch c {
	case routerRole:
		return "router", p.primaryPCFamily()
	case drafterRole:
		return "drafter", p.primaryPCFamily()
	case 2:
		if p.q == nil || p.q.reviews[1] == nil || p.q.reviews[1].env.Family == "" {
			return contours[c].role, ""
		}
		excluded := append(p.contributingFamilies(), p.q.reviews[1].env.Family)
		for _, candidate := range []string{p.problem.RefereeFamily, "anthropic", "deepseek", "google", "openai"} {
			if !slices.Contains(excluded, candidate) && p.policy.RedTeamPubs[candidate] != nil {
				return contours[c].role, candidate
			}
		}
		return contours[c].role, ""
	}
	return contours[c].role, p.primaryPCFamily()
}

type priorAssessment struct{ path, hash string }

func (p *paperFactory) remember(q *roundReplay) {
	for i, v := range q.reviews {
		if v != nil {
			p.prior[i] = priorAssessment{roundDir(q.build.receipt.Round) + contours[i].structured, v.env.StructuredOutputSHA256}
		}
	}
	p.previous = q
}

func draftInput(name string) bool {
	if name == defensePath || name == texPath || name == claimsPath || name == bibPath {
		return true
	}
	rel, ok := strings.CutPrefix(name, paperDir)
	return ok && vectorPath.MatchString(rel)
}

func (p *paperFactory) draftInputs(paths map[string]priorAssessment, repair *paper.Contour0AttemptReceipt) {
	if repair != nil {
		for name, hash := range repair.InputSHA256 {
			if draftInput(name) {
				paths[name] = priorAssessment{name, hash}
			}
		}
	} else if p.previous != nil {
		for name, hash := range p.previous.build.files {
			if path := livePaperPath(name); draftInput(path) {
				paths[path] = priorAssessment{roundDir(p.round-1) + "snapshot/" + name, hash}
			}
		}
	}
}

func (p *paperFactory) priorInputs(paths map[string]priorAssessment, c int) {
	prior := roundDir(p.round - 1)
	paths["prior/round_receipt.json"] = priorAssessment{prior + "round_receipt.json", p.previous.receiptHash}
	if c > 0 {
		paths["prior/rebuttal_delta.json"] = priorAssessment{prior + "rebuttal_delta.json", p.bindingsV2.PriorRebuttalDeltaSHA256}
		paths["prior/rebuttal_delta.md"] = priorAssessment{prior + "rebuttal_delta.md", ""}
	}
	for i, a := range p.prior {
		if a.path != "" && (i == c || c == drafterRole && p.previous.reviews[i] != nil) {
			paths["prior/"+contours[i].structured] = a
		}
	}
}

// Assemble only the shim's closed evidence vocabulary. Prior reviews are
// role-local except for the rebutter; no sibling reports, keys or run mount.
func (p *paperFactory) request(c int, repair *paper.Contour0AttemptReceipt) (paperRequest, error) {
	var req paperRequest
	paths := map[string]priorAssessment{}
	add := func(name, hash string) { paths[name] = priorAssessment{name, hash} }
	for _, name := range []string{admission.ProblemPath, admission.ClearancePath, admission.ScriptPath, admission.ReceiptPath, admission.ScorecardPath, metaPath, guardPath} {
		add(name, "")
	}
	add(admission.ChallengePath, p.problem.ChallengeSHA256)
	add(admission.ExtractsPath, p.sourcesHash)
	add(auditPath, p.profile.AuditReceiptSHA256)
	add(profilePath, p.profileHash)
	if pin := p.bindingsV2.CitationsTraceSHA256; pin != "" && c != routerRole {
		add(tracePath, pin)
	}
	for _, f := range p.receipt.SolutionFiles {
		add(proofDir+"/"+f.Path, f.SHA256)
	}
	switch c {
	case routerRole:
		req.Bindings = map[string]string{"venue_profile": p.opts.VenueProfile, "proof_profile_sha256": p.profileHash}
	case drafterRole:
		bindings := map[string]any{"run_id": p.problem.RunID, "round": p.round, "attempt": p.attempt, "venue_profile": p.opts.VenueProfile}
		if pin := p.bindingsV2.CitationsTraceSHA256; pin != "" {
			bindings["citations_trace_sha256"] = pin
		}
		req.Bindings = bindings
		add(modePath, p.modeHash)
		p.draftInputs(paths, repair)
	default:
		req.Bindings = p.bindingsV2
		for name, hash := range p.q.build.files {
			add(livePaperPath(name), hash)
		}
	}
	if p.previous != nil {
		p.priorInputs(paths, c)
	}
	req.Evidence = make(map[string][]byte, len(paths))
	remaining := pcInputLimit * 3 / 4
	for name, src := range paths {
		b, err := document(p.root, src.path, 128<<20)
		if err != nil || src.hash != "" && digest(b) != src.hash {
			return req, fmt.Errorf("missing or changed role evidence: %s", name)
		}
		remaining -= len(b)
		if remaining < 0 || len(paths) > 4096 || p.bib.Credentials.ContainsSecret(string(b)) {
			return req, errors.New("oversized or sensitive role evidence")
		}
		req.Evidence[name] = b
	}
	var err error
	req.Task, err = p.paperTask(c, repair)
	return req, err
}

func (p *paperFactory) dispatch(c int, repair *paper.Contour0AttemptReceipt) ([]byte, error) {
	role, family := p.actor(c)
	if family == "" {
		return nil, fmt.Errorf("no trusted independent family for %s", role)
	}
	if err := p.state(role); err != nil {
		return nil, err
	}
	if err := p.clearance(p.ctx, ""); err != nil {
		return nil, err
	}
	req, err := p.request(c, repair)
	if err != nil {
		return nil, err
	}
	out, err := p.invoke(p.ctx, role, family, req)
	if err != nil {
		return nil, err
	}
	if len(out) == 0 || len(out) > pcOutputLimit || p.bib.Credentials.ContainsSecret(string(out)) {
		return nil, fmt.Errorf("invalid or sensitive %s output", role)
	}
	return out, p.ctx.Err()
}

func (p *paperFactory) routeInitial() error {
	raw, err := p.dispatch(routerRole, nil)
	if err != nil {
		return err
	}
	var response paperResponse
	var env paper.ModeDecisionEnvelope
	if novelty.Decode(raw, &response) != nil || novelty.Decode(response.Envelope, &env) != nil {
		return errors.New("malformed router output")
	}
	d := env.Decision
	_, wantFamily := p.actor(routerRole)
	structured, err := novelty.Canonical(d)
	if err != nil || response.Structured != string(structured) || response.Report != d.Rationale || wantFamily == "" || d.Family != wantFamily ||
		d.DowngradeCount != 0 || d.ProofProfileSHA256 != p.profileHash || d.VenueProfile != p.opts.VenueProfile ||
		p.policy.ModelToFamily(d.Model) != d.Family || !novelty.VerifyV3(p.policy, novelty.V3ModeDecision, d, env.Signature) {
		return errors.New("unauthenticated or unbound initial router decision")
	}
	if err := paper.ValidateModeDecision(d); err != nil {
		return err
	}
	for _, group := range [][]string{d.ProofAllocation.MainText, d.ProofAllocation.Appendix, d.ProofAllocation.Blueprint} {
		for _, name := range group {
			if !p.decls[name] {
				return errors.New("unknown router allocation")
			}
		}
	}
	return p.storeJSON(modePath, env, true)
}

func (p *paperFactory) prepareMode(hasAttempts bool) error {
	if !present(p.root, modePath) {
		if p.previous != nil || hasAttempts {
			return errors.New("missing signed mode history")
		}
		if err := p.routeInitial(); err != nil {
			return err
		}
	}
	_, hash, err := readJSON[paper.ModeDecisionEnvelope](p.root, modePath)
	if err != nil {
		return err
	}
	if q := p.previous; q != nil && q.closedBy == "downgrade_redraft" && hash == q.build.meta.ModeDecisionSHA256 && !hasAttempts {
		if err := p.downgrade(q); err != nil {
			return err
		}
		_, hash, err = readJSON[paper.ModeDecisionEnvelope](p.root, modePath)
		if err != nil {
			return err
		}
	}
	s := &sealedPaper{files: map[string]string{}, receipt: paper.Contour0Receipt{Round: p.round},
		meta: paper.BuildMetaV2{ProofProfileSHA256: p.profileHash, VenueProfile: p.opts.VenueProfile, ModeDecisionSHA256: hash}}
	if err := p.checkRouting(s, paperDir); err != nil {
		return err
	}
	if err := p.route(s); err != nil {
		return err
	}
	p.mode, p.modeHash = s.mode, hash
	return nil
}

func (p *paperFactory) downgrade(q *roundReplay) error {
	d, editor := q.build.mode, q.reviews[3]
	if err := paper.ValidateDowngrade(d.Mode, editor.editor.DowngradeTo, d.DowngradeCount); err != nil {
		return err
	}
	d.PreviousMode, d.Mode, d.DowngradeCount = d.Mode, editor.editor.DowngradeTo, 1
	d.PriorModeDecisionSHA256, d.C3ReviewSHA256 = q.build.meta.ModeDecisionSHA256, editor.hash
	d.Rationale = "Editor veto in " + roundDir(p.round-1) + contours[3].report + "; original routing: " + d.Rationale
	names := slices.Concat(d.ProofAllocation.MainText, d.ProofAllocation.Appendix)
	d.ProofAllocation = paper.ProofAllocation{}
	if d.Mode == paper.ShortBlueprint {
		d.ProofAllocation.Blueprint = names
	} else {
		d.ProofAllocation.Appendix = names
	}
	if err := paper.ValidateModeDecision(d); err != nil {
		return err
	}
	sig, err := p.sign(novelty.V3ModeDecision, d)
	if err != nil {
		return err
	}
	return p.storeJSON(modePath, paper.ModeDecisionEnvelope{Decision: d, Signature: sig}, false)
}

// Reject unexpected output names before publishing even the first byte. The
// installed shim already rejects symlinks/hardlinks in /out. Recheck its wire
// inventory here and compute all figure identities in the trusted parent.
func (p *paperFactory) validateDraft(files map[string][]byte) ([]paper.FigureInput, error) {
	required := map[string]bool{"paper.tex": true, "references.bib": true, "claim_map.json": true, "DEFENSE_RU.md": true}
	if p.previous != nil {
		required["rebuttal_delta.json"], required["rebuttal_delta.md"] = true, true
	}
	figures := []paper.FigureInput{}
	for _, name := range slices.Sorted(maps.Keys(files)) {
		b := files[name]
		if !fs.ValidPath(name) || len(files) > 256 || len(bytes.TrimSpace(b)) == 0 || p.bib.Credentials.ContainsSecret(string(b)) {
			return nil, errors.New("invalid or sensitive drafter file")
		}
		if vectorPath.MatchString(name) {
			figures = append(figures, paper.FigureInput{Path: paperDir + name, SHA256: digest(b)})
			continue
		}
		if !required[name] || !utf8.Valid(b) || bytes.IndexByte(b, 0) >= 0 {
			return nil, errors.New("unexpected or non-text drafter output")
		}
		delete(required, name)
	}
	var claims ClaimMap
	if len(required) != 0 || novelty.Decode(files["claim_map.json"], &claims) != nil || claims.SchemaVersion != "ar.claim_map.v1" {
		return nil, errors.New("incomplete drafter output or invalid claim map")
	}
	labels := map[string]bool{}
	for _, token := range texCommand.FindAllStringSubmatch(uncomment(string(files["paper.tex"])), -1) {
		if token[1] != "" {
			labels[token[1]] = true
		}
	}
	if err := p.checkClaims(claims.Claims, labels); err != nil {
		return nil, err
	}
	for _, claim := range claims.Claims {
		if !labels[claim.TeXLabel] {
			return nil, errors.New("duplicate claim label")
		}
		delete(labels, claim.TeXLabel)
	}
	return figures, nil
}

func (p *paperFactory) delta(files map[string][]byte) (paper.RebuttalDelta, error) {
	var d paper.RebuttalDelta
	var reply struct {
		Entries []paper.RebuttalDeltaEntry `json:"entries"`
	}
	if novelty.Decode(files["rebuttal_delta.json"], &reply) != nil {
		// A complete DTO is also accepted, but never trust its bindings.
		if novelty.Decode(files["rebuttal_delta.json"], &d) != nil {
			return d, errors.New("invalid rebuttal_delta.json")
		}
		reply.Entries = d.Entries
	}
	q := p.previous
	seen := map[string]bool{}
	for _, e := range reply.Entries {
		if e.Contour < 1 || e.Contour > 3 || q.reviews[e.Contour] == nil || seen[e.FindingID] || strings.TrimSpace(e.Response) == "" || strings.TrimSpace(e.Location) == "" {
			return d, errors.New("invalid rebuttal entry")
		}
		if f, ok := q.reviews[e.Contour].findings[e.FindingID]; !ok || f.hash != e.FindingSHA256 {
			return d, errors.New("unbound rebuttal finding")
		}
		seen[e.FindingID] = true
	}
	for _, v := range q.reviews {
		if v != nil {
			for id, f := range v.findings {
				if (f.severity == "MAJOR" || f.severity == "FATAL") && !seen[id] {
					return d, errors.New("omitted rebuttal finding")
				}
			}
		}
	}
	tex := files["paper.tex"]
	diff, err := texDiffSHA256(p.round-1, q.build.tex, tex)
	return paper.RebuttalDelta{SchemaVersion: paper.RebuttalDeltaSchema, RunID: p.problem.RunID, PriorRound: p.round - 1, Round: p.round,
		PriorRoundReceiptSHA256: q.receiptHash, PriorPaperTeXSHA256: q.build.meta.PaperTeXSHA256, PaperTeXSHA256: digest(tex),
		TeXDiffSHA256: diff, ReportSHA256: digest(files["rebuttal_delta.md"]), Entries: reply.Entries}, err
}

// Keep one atomic staging record until the attempt is durable. A crash in the
// middle of publication replays the same validated bundle, not another actor.
func (p *paperFactory) draft(repair *paper.Contour0AttemptReceipt, pending string) ([]paper.FigureInput, error) {
	cached := present(p.root, pending)
	var raw []byte
	var err error
	if cached {
		raw, err = document(p.root, pending, pcOutputLimit)
	} else {
		raw, err = p.dispatch(drafterRole, repair)
	}
	if err != nil {
		return nil, err
	}
	var response draftResponse
	if novelty.Decode(raw, &response) != nil {
		return nil, errors.New("invalid drafter staging protocol")
	}
	files := response.Files
	figures, err := p.validateDraft(files)
	if err != nil {
		return nil, err
	}
	if p.previous != nil {
		d, err := p.delta(files)
		if err != nil {
			return nil, err
		}
		files["rebuttal_delta.json"], err = novelty.Canonical(d)
		if err != nil {
			return nil, err
		}
	}
	if !cached {
		if err := p.store(pending, raw, true); err != nil {
			return nil, err
		}
	}
	for _, name := range slices.Sorted(maps.Keys(files)) {
		dest := livePaperPath(name)
		if strings.HasPrefix(name, "rebuttal_delta.") {
			dest = roundDir(p.round-1) + name
		}
		if err := paperMkdir(p.root, filepath.Dir(dest)); err != nil {
			return nil, err
		}
		if err := p.store(dest, files[name], false); err != nil {
			return nil, err
		}
	}
	return figures, nil
}

func (p *paperFactory) reviewResponse(c int, pending string) (paperResponse, []byte, error) {
	var response paperResponse
	dir, spec := roundDir(p.round), contours[c]
	if present(p.root, dir+spec.review) {
		// The envelope is published last. Once visible, no staging file can
		// repair a missing or altered immutable report or structured audit.
		env, err := document(p.root, dir+spec.review, maxDocument)
		if err != nil {
			return response, nil, err
		}
		report, err := document(p.root, dir+spec.report, maxDocument)
		if err != nil {
			return response, nil, err
		}
		body, err := document(p.root, dir+spec.structured, maxDocument)
		return paperResponse{env, string(report), string(body)}, nil, err
	}
	if p.q.sequence < p.q.steps || present(p.root, dir+"round_receipt.json") || p.next < len(p.decisions) || present(p.root, ownerOverridePath) {
		return response, nil, errors.New("missing review in durable PC history")
	}
	var raw []byte
	var err error
	if present(p.root, pending) {
		raw, err = document(p.root, pending, pcOutputLimit)
	} else {
		if present(p.root, dir+spec.report) || present(p.root, dir+spec.structured) {
			return response, nil, errors.New("orphaned PC review output")
		}
		raw, err = p.dispatch(c, nil)
	}
	if err != nil {
		return response, nil, err
	}
	if novelty.Decode(raw, &response) != nil {
		return response, nil, errors.New("invalid PC transport response")
	}
	return response, raw, nil
}

// Authenticate and apply the verifier's full scientific checks BEFORE making
// a new review visible. An illegal veto is recordable only as an irrevocable
// rejection; it must never become a valid predecessor or an override target.
func (p *paperFactory) assess(c int, out paperResponse) (*pcReview, bool, error) {
	q, spec := p.q, contours[c]
	v := &pcReview{hash: digest(out.Envelope), findings: map[string]finding{}}
	e := &v.env
	if novelty.Decode(out.Envelope, e) != nil || e.SchemaVersion != paper.PCReviewSchema || e.Role != spec.role || e.Round != p.round || e.StructuredOutputSchema != spec.schema {
		return nil, false, errors.New("PC review schema, role or round mismatch")
	}
	exclude := p.contributingFamilies()
	if c == 2 {
		exclude = append(exclude, q.reviews[1].env.Family)
	}
	report, structured := []byte(out.Report), []byte(out.Structured)
	_, family := p.actor(c)
	if !p.independent(*e, family, exclude, p.sessions, report, structured) {
		if err := p.reviewBindingError(*e, family, exclude, p.sessions, report, structured); err != nil {
			return nil, false, err
		}
		return nil, false, errors.New("invalid PC Ed25519 signature")
	}
	if len(bytes.TrimSpace(report)) == 0 || !utf8.Valid(report) || verdictLine.Match(report) && !singleVerdict(report, e.Verdict) {
		return nil, false, errors.New("empty or contradictory PC report")
	}
	var err error
	illegal := false
	switch c {
	case 1:
		err = v.checkStatements(p.run, q.build, structured)
	case 2:
		err = v.checkAStar(q.build, structured)
	case 3:
		err = v.checkEditor(q.build, structured)
		if err != nil && e.Verdict == "DOWNGRADE_MODE" {
			// ValidateDowngrade is checkEditor's final check, after schema,
			// findings and per-page validation. No other error is recoverable.
			direction := paper.ValidateDowngrade(p.mode.Mode, v.editor.DowngradeTo, p.mode.DowngradeCount)
			if direction != nil && direction.Error() == err.Error() {
				illegal, err = true, nil
			}
		}
	}
	if err != nil {
		return nil, false, fmt.Errorf("%s: %w", spec.structured, err)
	}
	if err := q.reconcile(c, v); err != nil {
		return nil, false, fmt.Errorf("C%d prior_finding_resolutions: %w", c, err)
	}
	return v, illegal, nil
}

func (p *paperFactory) review(c int) (bool, error) {
	dir, spec := roundDir(p.round), contours[c]
	pending := fmt.Sprintf("%s.review-r%d-c%d", paperDir, p.round, c)
	out, raw, err := p.reviewResponse(c, pending)
	if err != nil {
		return false, err
	}
	v, illegal, err := p.assess(c, out)
	if err != nil {
		return false, err
	}
	if raw != nil {
		if err := p.once(pending, raw); err != nil {
			return false, err
		}
		for _, file := range []struct {
			name string
			raw  []byte
		}{{spec.report, []byte(out.Report)}, {spec.structured, []byte(out.Structured)}, {spec.review, out.Envelope}} {
			if err := p.once(dir+file.name, file.raw); err != nil {
				return false, err
			}
		}
	}
	if present(p.root, pending) {
		if err := p.root.Remove(pending); err != nil {
			return false, err
		}
	}
	q := p.q
	q.reviews[c] = v
	q.files[spec.report], q.files[spec.structured], q.files[spec.review] = true, true, true
	return illegal, nil
}
