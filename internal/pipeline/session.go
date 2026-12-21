package pipeline

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json/jsontext"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
)

func hintIDs(events []HintEvent) []string {
	ids := make([]string, len(events))
	for i, event := range events {
		ids[i] = event.HintID
	}
	return ids
}

func (e *proofEngine) syncInbox() ([]HintEvent, error) {
	if err := syncHintsAtBoundary(e.root, e.guard.WavesCompleted); err != nil {
		return nil, err
	}
	var inbox []HintEvent
	raw, err := e.pin.ReadFile(hintInbox, maxSource)
	if err != nil || novelty.Decode(raw, &inbox) != nil {
		return nil, errors.New("invalid hint inbox")
	}
	return inbox, nil
}

func (e *proofEngine) appendACKs(ids []string) error {
	if len(ids) == 0 {
		return nil
	}
	hintsMu.Lock()
	defer hintsMu.Unlock()
	f, err := lockHints(e.root, hintACK, true)
	if err != nil {
		return err
	}
	defer f.Close()
	previous, err := hintBytes(e.root, hintACK, f)
	if err != nil {
		return err
	}
	batch := make([]HintEvent, len(ids))
	for i, id := range ids {
		batch[i] = HintEvent{HintID: id, Wave: e.guard.WavesCompleted, Status: "acknowledged", Source: "strategist_controller", Timestamp: timestamp()}
	}
	return appendHints(e.root, hintACK, f, previous, batch)
}

func (e *proofEngine) triage(ctx context.Context) error {
	before := hintIDs(e.inbox)
	inbox, err := e.syncInbox()
	if err != nil {
		return err
	}
	e.inbox = inbox
	if len(e.schedule.active) > 0 && slices.ContainsFunc(inbox, func(h HintEvent) bool { return !slices.Contains(before, h.HintID) }) {
		return e.strategize(ctx, "hint_triage", nil)
	}
	return nil
}

func (e *proofEngine) plans() []proof.BlueprintBranch {
	var out []proof.BlueprintBranch
	for _, b := range e.schedule.ranked() {
		out = append(out, b.plan)
	}
	return out
}

const strategistTask = `Plan a Lean proof of the exact Challenge target. Use the graph, Vault, screens, obstructions and hints as evidence. Return only this closed structured_json shape, all keys mandatory:
{"schema_version":"ar.blueprint_plan.v1","mode":"MODE","acknowledged_hint_ids":[],"hint_plan_bindings":[],"midproof_queries":[],"query_dispositions":[],"branches":[{"branch_id":"b01","strategy_summary":"...","nodes":[{"node_id":"base","node_revision":1,"parent_node_id":"target","depth":1,"deps":[],"critical":true,"lean_statement":"True","tactic_family":"simp","falsify_spec":{"schema_version":"ar.sublemma_check.v1","node_id":"base","node_revision":1,"lean_statement_sha256":"","lean_statement":"True","kind":"auto","variables":[],"assumptions":[],"conclusion":"","smt2_conclusion":""}}]}]}
Use real propositions, not the example. Leave the digest explicitly empty for controller computation. Use unique lower-case node slugs (up to 32 characters); deps are prerequisite slugs in that branch. Increase revision on statement changes. Preserve recursive child depths and parent links. Return the complete active portfolio except split_sorry: only the requested branch and 2..4 NEW children at parent_depth+1, linking to parent_node_id. Do not depend on the parent. Only use current or next allocated branch IDs, in order. New nodes outside splits have depth 1. Bind each ACK to {hint_id,action,branch_id,node_ids} using spawn_branch, augment_constraints or a structural pivot_branch; prose alone is insufficient. In hint_triage apply every delivered hint. When can_request_lookup is true and literature or Mathlib lookup helps (or a delivered hint requests a public lookup), populate midproof_queries with {source,query,branch_id,top_k} (source one of loogle_mathlib4, arxiv_api, openalex_works, github_code, formal_conjectures); each query must use only words from problem.json public_search_terms, basic math terms, or Mathlib types (never private declaration/run names or unlisted author names). On refinement classify every delivered result with {query_id,disposition,citation_key,canonical_id,discard_reason}: used_in_plan with an actual hit or discarded with reason; unused strings empty.`

func (e *proofEngine) strategistRequest(mode string, split *splitRequest) (runnerRequest, error) {
	evidence, err := e.evidence()
	if err != nil {
		return runnerRequest{}, err
	}
	if split != nil {
		src, err := e.pin.ReadFile(branchDir(split.BranchID)+"/"+split.File, maxSource)
		if err != nil {
			return runnerRequest{}, err
		}
		evidence[split.File] = src
	}
	family := e.options.StrategistFamily
	if family == "" {
		family = e.problem.ProverFamily
	}
	active := e.plans()
	if err := e.alignRevisions(active); err != nil {
		return runnerRequest{}, err
	}
	state, err := novelty.Canonical(struct {
		Mode      string                  `json:"mode"`
		Capacity  int                     `json:"max_branches"`
		Slots     []string                `json:"available_ids"`
		Active    []proof.BlueprintBranch `json:"ranked_active_branches"`
		Split     *splitRequest           `json:"split,omitzero"`
		CanLookup bool                    `json:"can_request_lookup"`
	}{mode, e.schedule.capacity, e.schedule.slots(), active, split, !e.refined})
	if err != nil {
		return runnerRequest{}, err
	}
	task := strings.Replace(strategistTask, "MODE", mode, 1) + "\nCurrent controller state: " + string(state)
	return runnerRequest{Role: "strategist", Family: family, Task: task, Evidence: evidence}, nil
}

// The only digest placeholder accepted from the isolated (shell-less)
// planner is an explicitly present empty string. Never repair a supplied
// wrong hash, omission, revision, or solver/Lean statement discrepancy.
func decodePlan(raw []byte, mode string, delivered []string) (proof.BlueprintPlan, error) {
	var p proof.BlueprintPlan
	if err := novelty.Decode(raw, &p); err != nil {
		return p, err
	}
	for _, b := range p.Branches {
		for i := range b.Nodes {
			s := &b.Nodes[i].FalsifySpec
			if s.LeanStatementSHA256 == "" {
				s.LeanStatementSHA256 = digest([]byte(s.LeanStatement))
			}
		}
	}
	if p.Validate() != nil || p.Mode != mode {
		return p, errors.New("invalid blueprint plan")
	}
	if err := proof.ValidateQueryDispositions(delivered, p.QueryDispositions); err != nil {
		return p, fmt.Errorf("query_dispositions: %w", err)
	}
	return p, nil
}

func (e *proofEngine) lookup(ctx context.Context, turn *proof.StrategistTurn, p proof.BlueprintPlan, req *runnerRequest) ([]string, error) {
	if e.refined || len(p.MidproofQueries) > e.options.MaxMidproofQueries {
		return nil, proof.ErrMidproofQuota
	}
	client := proof.Retriever{RunDir: e.root.Name(), PolicyPath: e.policyPath, CredentialsEnv: e.options.CredentialsEnv, MaxQueries: e.options.MaxMidproofQueries, StrategistTokenFile: turn.TokenFile(), Transport: e.tools.transport}
	branches := byBranch(p.Branches)
	var delivered []string
	var accepted []proof.MidproofQuery
	var rejected int
	for _, q := range p.MidproofQueries {
		if _, ok := branches[q.BranchID]; !ok {
			return nil, proof.ErrInvalid
		}
		refs, err := client.Lookup(ctx, q)
		if errors.Is(err, proof.ErrPrivateQuery) {
			rejected++
			continue
		}
		if err != nil {
			return nil, err
		}
		raw, err := novelty.Canonical(refs)
		if err != nil {
			return nil, err
		}
		req.Evidence[proofDir+"/retrieved_refs/"+refs.QueryID+".json"] = raw
		delivered = append(delivered, refs.QueryID)
		accepted = append(accepted, q)
	}
	if len(delivered) == 0 {
		return nil, nil
	}
	e.refined = true
	p.MidproofQueries = accepted
	raw, err := novelty.Canonical(p)
	if err != nil {
		return nil, err
	}
	req.Evidence[blueprintPath] = raw
	req.Task += "\nRefine that plan in the same mode using the retrieved_refs files. No more queries. Required dispositions: " + strings.Join(delivered, ", ")
	if rejected > 0 {
		req.Task += fmt.Sprintf(" (%d unauthorized query blocked by privacy filter with 0 external calls.)", rejected)
	}
	return delivered, nil
}

// Mint a separate host-only capability for each turn, including refinement.
// Close it before another role, a child screen or a second turn can start.
func (e *proofEngine) askStrategist(ctx context.Context, mode string, split *splitRequest) (proof.BlueprintPlan, error) {
	return e.askStrategistNote(ctx, mode, split, "")
}

func (e *proofEngine) askStrategistNote(ctx context.Context, mode string, split *splitRequest, note string) (proof.BlueprintPlan, error) {
	req, err := e.strategistRequest(mode, split)
	var plan proof.BlueprintPlan
	if err != nil {
		return plan, err
	}
	if note != "" {
		req.Task += "\n" + note
	}
	var delivered []string
	ask := func() (err error) {
		turn, err := proof.BeginStrategistTurn(e.root.Name())
		if err != nil {
			return err
		}
		defer func() { err = errors.Join(err, turn.Close()) }()
		raw, err := e.callRunner(ctx, req)
		if err != nil {
			return err
		}
		plan, err = decodePlan(raw, mode, delivered)
		if err != nil {
			return err
		}
		if err := checkDeliveredHits(plan.QueryDispositions, req.Evidence); err != nil {
			return err
		}
		if len(plan.MidproofQueries) == 0 {
			return nil
		}
		if _, _, err = e.previewPlan(plan, split); err != nil {
			return err
		}
		delivered, err = e.lookup(ctx, turn, plan, &req)
		if err == nil && len(delivered) == 0 {
			plan.MidproofQueries = []proof.MidproofQuery{}
		}
		return err
	}
	if err = ask(); err == nil && len(delivered) > 0 {
		err = ask()
	}
	return plan, err
}

// Reject invented bibliography identities before spending a Formalizer
// turn. FinalizeWinningCitations rechecks the durable bytes at commit time.
func checkDeliveredHits(dispositions []proof.QueryDisposition, evidence map[string][]byte) error {
	for _, q := range dispositions {
		if q.Disposition == "discarded" {
			continue
		}
		var refs proof.RetrievedRefs
		raw := evidence[proofDir+"/retrieved_refs/"+q.QueryID+".json"]
		if novelty.Decode(raw, &refs) != nil || refs.QueryID != q.QueryID || !slices.ContainsFunc(refs.Hits, func(h novelty.MidproofHit) bool {
			return (q.CitationKey == "" || q.CitationKey == h.CitationKey) && (q.CanonicalID == "" || q.CanonicalID == h.CanonicalID)
		}) {
			return errors.New("query_dispositions: undelivered citation identity")
		}
	}
	return nil
}

func (e *proofEngine) previewPlan(p proof.BlueprintPlan, split *splitRequest) ([]proof.BlueprintBranch, proof.ProofGraph, error) {
	plans := slices.Clone(p.Branches)
	var graph proof.ProofGraph
	splitIdx := -1
	if split != nil {
		if len(p.Branches) != 1 || p.Branches[0].BranchID != split.BranchID || len(p.AcknowledgedHintIDs) != 0 {
			return nil, graph, proof.ErrInvalid
		}
		b := e.schedule.active[split.BranchID]
		if b == nil {
			return nil, graph, proof.ErrInvalid
		}
		next, err := splitPlan(b, split.Parent, p.Branches[0].Nodes)
		if err != nil {
			return nil, graph, err
		}
		plans = e.plans()
		for i, old := range plans {
			if old.BranchID == split.BranchID {
				plans[i], splitIdx = next, i
				continue
			}
			if sibling := e.schedule.active[old.BranchID]; sibling != nil && sibling.committedPlan.BranchID != "" {
				plans[i] = cloneBranch(sibling.committedPlan)
			}
		}
		if splitIdx < 0 {
			return nil, graph, proof.ErrInvalid
		}
	} else {
		if err := e.schedule.checkAllocation(plans); err != nil {
			return nil, graph, err
		}
		for _, bp := range plans {
			b := e.schedule.active[bp.BranchID]
			if b == nil {
				b = newBranch(bp.BranchID)
			}
			for _, n := range bp.Nodes {
				if err := b.checkRevision(n); err != nil {
					return nil, graph, err
				}
			}
		}
	}
	if err := validateHintBindings(e.plans(), p, hintIDs(e.inbox)); err != nil {
		return nil, graph, err
	}
	if p.Mode == "hint_triage" && len(p.AcknowledgedHintIDs) != len(e.inbox) {
		return nil, graph, errors.New("unresolved delivered hints at triage")
	}
	// Validate the model's own revision transition first. A helper may have
	// consumed that revision even while hint triage was in flight. A split
	// never realigns unaffected sibling branches: their reviewed snapshot must
	// keep its exact CanonicalDigest and CriticReviewSHA256.
	if split != nil {
		single := []proof.BlueprintBranch{plans[splitIdx]}
		if err := e.alignRevisions(single); err != nil {
			return nil, graph, err
		}
		plans[splitIdx] = single[0]
	} else if err := e.alignRevisions(plans); err != nil {
		return nil, graph, err
	}
	graph, err := e.planGraphForSplit(plans, split)
	return plans, graph, err
}

func (e *proofEngine) strategize(ctx context.Context, mode string, split *splitRequest) error {
	published := false
	for {
		p, err := e.askStrategist(ctx, mode, split)
		if err != nil {
			return err
		}
		reviewed := split == nil && e.mode == portfolio && oneOfMode(mode, "blueprint", "replacement", "hint_triage")
		if reviewed {
			p, err = e.criticReviewPlan(ctx, p, mode, &published)
			if err != nil {
				return err
			}
		}
		var commitErr error
		for attempt := 0; ; attempt++ {
			commitErr = e.commitPlan(ctx, p, split)
			if !errors.Is(commitErr, errRealignCritic) {
				break
			}
			if !reviewed || attempt >= 3 {
				return commitErr
			}
			// A concurrent portfolio RPC aligned a helper after the critic
			// review. Rebind only the critic state before retrying the commit.
			p, err = e.criticReviewPlan(ctx, p, mode, &published)
			if err != nil {
				return err
			}
		}
		if commitErr != errReviseSplit {
			return commitErr
		}
	}
}

func oneOfMode(mode string, choices ...string) bool {
	for _, c := range choices {
		if mode == c {
			return true
		}
	}
	return false
}

var (
	errReviseSplit   = errors.New("revise refuted split")
	errRealignCritic = errors.New("critic review requires realignment")
)

// Do not hold the interactive gate during the model turn. Serialize only
// the final log replay, revision allocation and durable screens.
func (e *proofEngine) commitPlan(ctx context.Context, p proof.BlueprintPlan, split *splitRequest) error {
	e.rpcMu.Lock()
	defer e.rpcMu.Unlock()
	if err := e.absorbObstructions(); err != nil {
		return err
	}
	preCommit := map[string]proof.BlueprintBranch{}
	if split == nil && e.mode == portfolio {
		for _, bp := range p.Branches {
			preCommit[bp.BranchID] = bp
		}
	}
	plans, g, err := e.previewPlan(p, split)
	if err != nil {
		return err
	}
	if split == nil && e.mode == portfolio {
		for _, bp := range plans {
			pre, ok := preCommit[bp.BranchID]
			if !ok || bp.LineageID != pre.LineageID || bp.CanonicalDigest() != pre.CanonicalDigest() {
				return errRealignCritic
			}
		}
	}
	var prior proof.BlueprintBranch
	if split != nil {
		b := e.schedule.active[split.BranchID]
		prior = b.plan
		b.splits[split.Parent]++
		if err := e.deriveSplitCriticBinding(plans, split.BranchID, prior); err != nil {
			return err
		}
	}
	active := map[string]*branch{}
	for _, bp := range plans {
		b := e.schedule.active[bp.BranchID]
		if b == nil {
			b = newBranch(bp.BranchID)
			e.schedule.allocated++
		}
		if split == nil || bp.BranchID == split.BranchID {
			b.plan = bp
			b.committedPlan = cloneBranch(bp)
		} else if b.committedPlan.BranchID == "" {
			b.committedPlan = cloneBranch(bp)
		}
		active[b.id()] = b
	}
	e.schedule.active, e.graph = active, g
	e.dispositions = append(e.dispositions, p.QueryDispositions...)
	p.Branches = plans
	if err := p.Validate(); err != nil {
		return err
	}
	if err = e.writeJSON(blueprintPath, p); err != nil {
		return err
	}
	if err = e.checkpoint("strategist:" + p.Mode); err != nil {
		return err
	}
	if err = e.appendACKs(p.AcknowledgedHintIDs); err != nil {
		return err
	}
	if err = syncHintsAtBoundary(e.root, e.guard.WavesCompleted); err != nil {
		return err
	}
	// Do not silently consume hints arriving while the planner was working.
	e.inbox = slices.DeleteFunc(e.inbox, func(h HintEvent) bool { return slices.Contains(p.AcknowledgedHintIDs, h.HintID) })
	err = adjudicate(e.schedule.ranked(), func(b *branch) error {
		if split != nil && b.id() != split.BranchID {
			return nil
		}
		return e.screenPlan(ctx, b, split)
	})
	if err != errReviseSplit {
		return err
	}
	return e.detachSplit(p, prior, split.Parent)
}

// splitPlan appends children. Undo just those additions and the parent's
// new dependencies, retaining any sibling revision advances and leaving
// refuted graph nodes and exact obstruction links in the next turn's evidence.
func (e *proofEngine) detachSplit(p proof.BlueprintPlan, prior proof.BlueprintBranch, parent string) error {
	b := e.schedule.active[prior.BranchID]
	b.pruneReason = ""
	b.plan.Nodes = b.plan.Nodes[:len(prior.Nodes)]
	for i, n := range prior.Nodes {
		if n.NodeID == parent {
			b.plan.Nodes[i].Deps = n.Deps
		}
	}
	b.committedPlan = cloneBranch(b.plan)
	plans := e.plans()
	for i, bp := range plans {
		if bp.BranchID == b.id() {
			plans[i] = cloneBranch(b.committedPlan)
			continue
		}
		if sibling := e.schedule.active[bp.BranchID]; sibling != nil && sibling.committedPlan.BranchID != "" {
			plans[i] = cloneBranch(sibling.committedPlan)
		}
	}
	p.Branches = plans
	g, err := e.planGraphForSplit(p.Branches, &splitRequest{BranchID: b.id()})
	if err != nil {
		return err
	}
	e.graph = g
	if err := e.writeJSON(blueprintPath, p); err != nil {
		return err
	}
	if err := e.checkpoint("revise_split:" + b.id() + ":" + parent); err != nil {
		return err
	}
	return errReviseSplit
}

// Recovery never launches a planner or a worker. Only a persisted, hash-bound
// obligation can replace a legacy refutation. Reuse an already published r+1
// screen if recovery itself was interrupted before the blueprint checkpoint.
func (e *proofEngine) rescreenLegacy(screens map[screenKey]proof.SubLemmaScreenRecord) error {
	legacy := map[screenKey]bool{}
	for k, s := range screens {
		if s.SchemaVersion == proof.SubLemmaScreenSchemaV1 && s.Verdict == "falsified" {
			legacy[k] = true
		}
	}
	if len(legacy) == 0 || !present(e.root, blueprintPath) {
		return nil
	}
	raw, err := e.pin.ReadFile(blueprintPath, maxSource)
	var plan proof.BlueprintPlan
	if err != nil || proof.Decode(raw, &plan) != nil {
		return proof.ErrInvalid
	}
	e.screened = map[screenKey]proof.SubLemmaScreenRecord{}
	ctx, cancel := context.WithTimeout(context.Background(), e.limit)
	defer cancel()
	e.falsifier.Authority = e.auth
	e.falsifier.Budget = e.tools.budget
	changed := false
	aligned := slices.Clone(plan.Branches)
	if err := e.alignRevisions(aligned); err != nil {
		return err
	}
	for i, prior := range plan.Branches {
		b := newBranch(prior.BranchID)
		migrate := false
		for j, item := range aligned[i].Nodes {
			old := plannedCheck(b.id(), prior.Nodes[j]).StatementRef
			ref := plannedCheck(b.id(), item).StatementRef
			n := graphNode(&e.graph, ref.NodeID)
			if n == nil || n.BranchID != b.id() || n.BlueprintID != item.NodeID || n.Status == "pruned" || (n.StatementRef() != old && n.StatementRef() != ref) {
				continue
			}
			if legacy[screenKey{b.id(), old}] {
				if ref.NodeRevision != old.NodeRevision+1 || item.Critical != n.Critical {
					return proof.ErrInvalid
				}
				n.NodeRevision = ref.NodeRevision
				plan.Branches[i].Nodes[j] = item
				migrate = true
			} else if _, cached := e.screened[screenKey{b.id(), ref}]; !cached || n.StatementRef() != ref {
				continue // never start a new, unrelated search on --recover
			}
			b.plan.Nodes = append(b.plan.Nodes, item)
		}
		if !migrate {
			continue
		}
		changed = true
		for _, item := range b.plan.Nodes {
			n := graphNode(&e.graph, nodeID(b.id(), item.NodeID))
			if n.Status == "superseded" {
				n.Status, n.UpdatedUTC = "proposed", timestamp()
			}
		}
		if e.tools.check == nil && e.falsifier.Budget == nil {
			e.falsifier.Budget, err = proof.NewBudget()
			if err != nil {
				return err
			}
			defer e.falsifier.Budget.Close()
		}
		if err := e.screenPlan(ctx, b, nil); err != nil {
			return err
		}
	}
	if !changed {
		return nil
	}
	if err := e.checkpoint("legacy_rescreened"); err != nil {
		return err
	}
	return e.writeJSON(blueprintPath, plan)
}

func (e *proofEngine) screenPlan(ctx context.Context, b *branch, split *splitRequest) error {
	check := e.tools.check
	if check == nil {
		check = e.falsifier.ScreenSubLemma
	}
	for _, n := range b.plan.Nodes {
		spec := plannedCheck(b.id(), n)
		key := screenKey{b.id(), spec.StatementRef}
		record, seen := e.screened[key]
		// Re-enter the locked publication path for cached refutations: the worker
		// may have died after the screen fsync but before the obstruction fsync.
		if !seen || record.Verdict == "falsified" && e.tools.check == nil {
			var err error
			record, err = check(ctx, e.root.Name(), b.id(), spec)
			if err != nil {
				return err
			}
			if record.Validate() != nil || record.StatementRef != spec.StatementRef || record.BranchID != b.id() {
				return proof.ErrInvalid
			}
			e.screened[key] = record
		}
		if record.Verdict != "falsified" {
			continue
		}
		if err := proof.VerifyScreenReplay(e.root.Name(), e.policy, record); err != nil {
			return err
		}
		if err := e.absorbObstructions(); err != nil {
			return err
		}
		if node := graphNode(&e.graph, record.NodeID); node == nil || node.Status != "falsified" || node.StatementRef() != record.StatementRef {
			return errors.New("missing replayed obstruction")
		}
		if n.Critical {
			b.pruneReason = "critical_node_falsified"
			if split != nil && split.BranchID == b.id() && n.ParentNodeID == split.Parent {
				b.pruneReason = "recursive_child_falsified"
			}
		}
	}
	if split != nil && b.pruneReason == "recursive_child_falsified" && b.splits[split.Parent] < 2 {
		return errReviseSplit
	}
	if b.pruneReason != "" {
		return e.prune(b, b.pruneReason)
	}
	return nil
}

// Pi persists an append-only journal per session, not one file per goal or
// wave. Pin one new journal and consume only complete records up to each EOF.
type piSession struct {
	dir, cwd, name string
	prior          map[string]bool
	identity       os.FileInfo
	offset         int64
	goalID         string
	waves          int
	terminal       bool
}

func snapshotSessions(base, cwd string) (*piSession, error) {
	// Match session-manager.js getDefaultSessionDirPath on the resolved cwd.
	encoded := strings.NewReplacer("/", "-", `\`, "-", ":", "-").Replace(strings.TrimPrefix(cwd, "/"))
	s := &piSession{dir: filepath.Join(base, "--"+encoded+"--"), cwd: cwd}
	var err error
	s.prior, err = s.journals()
	return s, err
}

func (s *piSession) journals() (map[string]bool, error) {
	if _, err := os.Lstat(s.dir); errors.Is(err, fs.ErrNotExist) {
		return nil, nil // Pi creates the directory on first use of this cwd.
	}
	root, err := openDir(s.dir)
	if err != nil {
		return nil, err
	}
	defer root.Close()
	entries, err := fs.ReadDir(root.FS(), ".")
	if err != nil {
		return nil, err
	}
	names := map[string]bool{}
	for _, entry := range entries {
		if strings.HasSuffix(entry.Name(), ".jsonl") {
			names[entry.Name()] = true
		}
	}
	return names, nil
}

func (s *piSession) bind() error {
	names, err := s.journals()
	if err != nil {
		return err
	}
	var fresh string
	for name := range names {
		if s.prior[name] {
			continue
		}
		if fresh != "" {
			return errors.New("ambiguous new Pi sessions in proof workspace")
		}
		fresh = name
	}
	s.name = fresh
	return nil
}

func (s *piSession) poll() error {
	if s.name == "" {
		if err := s.bind(); err != nil || s.name == "" {
			return err
		}
	}
	root, err := openDir(s.dir)
	if err != nil {
		return err
	}
	defer root.Close()
	f, err := openRegular(root, s.name)
	if err != nil {
		return err
	}
	defer f.Close()
	st, err := f.Stat()
	if err != nil || st.Size() < s.offset || s.identity != nil && !os.SameFile(st, s.identity) {
		return errors.New("Pi journal replaced or truncated")
	}
	s.identity = st
	return s.tail(io.NewSectionReader(f, s.offset, st.Size()-s.offset))
}

func (s *piSession) tail(reader io.Reader) error {
	scanner := bufio.NewScanner(reader)
	scanner.Buffer(nil, maxSource)
	scanner.Split(func(data []byte, _ bool) (int, []byte, error) {
		if i := bytes.IndexByte(data, '\n'); i >= 0 {
			return i + 1, data[:i], nil
		}
		return 0, nil, nil // a writer may still be appending this record
	})
	for scanner.Scan() {
		line := scanner.Bytes()
		if err := s.record(line); err != nil {
			return err
		}
		s.offset += int64(len(line) + 1)
	}
	return scanner.Err()
}

type piGoal struct {
	ID          string `json:"id"`
	CurrentWave int    `json:"currentWave"`
	Status      string `json:"status"`
}

type piSnapshot struct {
	Goal *piGoal `json:"goal"`
}

// Session records are an extensible upstream protocol. Never interpret text
// embedded in a message, tool result or unrelated compaction as a snapshot.
func (s *piSession) record(line []byte) error {
	var entry struct {
		Type       string         `json:"type"`
		CWD        string         `json:"cwd"`
		CustomType string         `json:"customType"`
		Data       jsontext.Value `json:"data"`
		Details    jsontext.Value `json:"details"`
	}
	if json.Unmarshal(line, &entry, jsontext.AllowDuplicateNames(false)) != nil {
		return errors.New("invalid Pi journal record")
	}
	switch {
	case entry.Type == "session" && entry.CWD != "" && entry.CWD != s.cwd:
		return errors.New("Pi journal workspace mismatch")
	case entry.Type == "custom" && entry.CustomType == "pi-persistent":
		var snapshot piSnapshot
		if json.Unmarshal(entry.Data, &snapshot) != nil {
			return errors.New("invalid Pi goal snapshot")
		}
		return s.progress(snapshot.Goal)
	case entry.Type == "compaction":
		return s.compaction(entry.Details)
	}
	return nil
}

func (s *piSession) compaction(raw jsontext.Value) error {
	var details struct {
		Source   string     `json:"source"`
		Version  int        `json:"version"`
		Snapshot piSnapshot `json:"snapshot"`
	}
	if len(raw) == 0 || !bytes.Contains(raw, []byte("pi-persistent-wave")) {
		return nil
	}
	if json.Unmarshal(raw, &details) != nil {
		return errors.New("invalid Pi wave rotation")
	}
	if details.Source != "pi-persistent-wave" {
		return nil
	}
	if details.Version != 1 || details.Snapshot.Goal == nil {
		return errors.New("unsupported Pi wave snapshot")
	}
	return s.progress(details.Snapshot.Goal)
}

func (s *piSession) progress(goal *piGoal) error {
	if goal == nil {
		return nil
	}
	if goal.CurrentWave < 1 || s.goalID != "" && s.goalID != goal.ID {
		return errors.New("invalid or replaced Pi proof goal")
	}
	s.goalID = goal.ID
	completed := goal.CurrentWave - 1
	switch goal.Status {
	case "blocked", "budget_limited", "paused", "complete":
		completed++
		s.terminal = true
	case "active", "usage_limited":
	default:
		return errors.New("unrecognized Pi goal status")
	}
	s.waves = max(s.waves, completed)
	return nil
}
