package pipeline

import (
	"cmp"
	"errors"
	"fmt"
	"maps"
	"math"
	"reflect"
	"regexp"
	"slices"
	"strings"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

const (
	fastPass  = "fast_pass"
	portfolio = "blueprint_portfolio"
	maxDepth  = 3
)

// A missing attempt is not a zero-sorry attempt. In particular, a branch
// can make progress without ever beating the global leader.
type branch struct {
	plan                                  proof.BlueprintBranch
	committedPlan                         proof.BlueprintBranch
	best, current, stalled, credit, score int
	previousError, pruneReason            string
	splits                                map[string]int
	lastSplitEpoch                        int
	vendored                              map[string]string
}

func cloneSlice[T any](s []T) []T {
	if s == nil {
		return nil
	}
	return append(make([]T, 0, len(s)), s...)
}

func cloneBranch(bp proof.BlueprintBranch) proof.BlueprintBranch {
	out := bp
	out.Nodes = cloneSlice(bp.Nodes)
	for i := range out.Nodes {
		n := &out.Nodes[i]
		n.Deps = cloneSlice(n.Deps)
		n.FalsifySpec.Assumptions = cloneSlice(n.FalsifySpec.Assumptions)
		if n.FalsifySpec.Variables != nil {
			vars := make([]proof.SolverVariable, len(n.FalsifySpec.Variables))
			copy(vars, n.FalsifySpec.Variables)
			for j := range vars {
				vars[j].Grid = cloneSlice(vars[j].Grid)
			}
			n.FalsifySpec.Variables = vars
		}
	}
	return out
}

func newBranch(id string) *branch {
	return &branch{plan: proof.BlueprintBranch{BranchID: id}, best: math.MaxInt, current: math.MaxInt, splits: map[string]int{}}
}

func (b *branch) id() string { return b.plan.BranchID }

var (
	diagnosticPath     = regexp.MustCompile(`(?:[A-Za-z]:)?[^\s:]*\.lean(?:[:(][0-9]+(?:[:,][0-9]+)?\)?)?:?`)
	diagnosticPosition = regexp.MustCompile(`(?i)\b(?:line|column|col)\s+[0-9]+\b|\b[0-9]+:[0-9]+:?`)
	proofSlug          = regexp.MustCompile(`^[a-z][a-z0-9_]{0,31}$`)
)

func errorSignature(messages []string) string {
	var parts []string
	for _, message := range messages {
		for line := range strings.SplitSeq(message, "\n") {
			line = diagnosticPath.ReplaceAllString(line, "")
			line = diagnosticPosition.ReplaceAllString(line, "")
			if text := strings.Join(strings.Fields(line), " "); text != "" {
				parts = append(parts, text)
			}
		}
	}
	slices.Sort(parts)
	return strings.Join(parts, "\n")
}

type observation struct {
	scan      screen
	messages  []string
	newCredit int
}

// Score uses the immediately preceding scan; progress uses the best ever
// non-empty scan. Regaining an old best does not reset the epoch stall cap.
func (b *branch) observe(o observation) bool {
	cur := math.MaxInt
	if o.scan.fingerprint != "" && len(o.scan.forbidden) == 0 {
		cur = o.scan.sorry
	}
	progress := cur < b.best || o.newCredit > 0
	delta := 0
	if b.current != math.MaxInt && cur < b.current {
		delta = b.current - cur
	}
	sig := errorSignature(o.messages)
	div := 0
	if sig != "" && b.previousError != "" && sig != b.previousError {
		div = 1
	}
	if cur >= b.current && o.newCredit == 0 {
		b.stalled++
	} else {
		b.stalled = 0
	}
	if b.pruneReason == "" {
		switch {
		case b.stalled >= 2:
			b.pruneReason = "stalled_checks"
		case b.stalled > 0 && sig != "" && sig == b.previousError:
			b.pruneReason = "repeated_error"
		}
	}
	b.score = 4*delta + 6*o.newCredit + 2*div - 3*b.stalled
	b.credit += o.newCredit
	b.best, b.current, b.previousError = min(b.best, cur), cur, sig
	return progress
}

func rankBranches(a, b *branch) int {
	return cmp.Or(cmp.Compare(b.score, a.score), cmp.Compare(a.current, b.current), cmp.Compare(b.credit, a.credit), strings.Compare(a.id(), b.id()))
}

// Only Domain 0 allocates branch subtrees. The Strategist can select a live
// branch or the next available slots, never resurrect a retired subtree.
type scheduler struct {
	capacity, allocated int
	active              map[string]*branch
	lineages            map[string]string // branch ID -> stable lineage ID
	freeLineages        []string          // sorted freed lineage IDs for replacement slots
	nextLineage         int
}

func newScheduler(mode string) scheduler {
	capacity := 2
	if mode == admission.Moonshot {
		capacity = 3
	}
	return scheduler{capacity: capacity, active: map[string]*branch{}, lineages: map[string]string{}}
}

func (s *scheduler) initLineages() {
	if s.lineages == nil {
		s.lineages = map[string]string{}
	}
}

// Assign stable lineage IDs per portfolio slot. Existing branches keep their
// lineage across waves; replacements inherit the lowest freed slot without
// touching unaffected siblings. Every returned lineage is unique.
func (s *scheduler) assignLineages(plans []proof.BlueprintBranch) error {
	s.initLineages()
	// A Strategist may echo lineage IDs in its JSON. Clear them so the
	// controller always assigns authoritative, unique lineages from scratch.
	for i := range plans {
		plans[i].LineageID = ""
	}
	lineageHeld := func(lineage string) bool {
		if slices.Contains(s.freeLineages, lineage) {
			return true
		}
		for _, v := range s.lineages {
			if v == lineage {
				return true
			}
		}
		return false
	}
	removeFree := func(lineage string) {
		s.freeLineages = slices.DeleteFunc(s.freeLineages, func(v string) bool { return v == lineage })
	}
	// Seed lineages already committed on active branches (for example after
	// recovery) so a live slot can never be allocated a second lineage.
	for id, b := range s.active {
		lineage := b.plan.LineageID
		if lineage == "" {
			continue
		}
		var n int
		if _, err := fmt.Sscanf(lineage, "l%02d", &n); err == nil && n > s.nextLineage {
			s.nextLineage = n
		}
		if _, ok := s.lineages[id]; ok || lineageHeld(lineage) {
			continue
		}
		s.lineages[id] = lineage
	}
	present := map[string]bool{}
	for _, p := range plans {
		present[p.BranchID] = true
	}
	// Reclaim every lineage absent from the new plan, even while its branch
	// is still listed in s.active: criticReviewPlan assigns lineages before
	// commitPlan installs the replacement active set.
	for id, lineage := range s.lineages {
		if present[id] {
			continue
		}
		delete(s.lineages, id)
		if lineage == "" || slices.Contains(s.freeLineages, lineage) {
			continue
		}
		held := false
		for _, v := range s.lineages {
			if v == lineage {
				held = true
				break
			}
		}
		if !held {
			s.freeLineages = append(s.freeLineages, lineage)
		}
	}
	slices.Sort(s.freeLineages)
	order := make([]int, len(plans))
	for i := range order {
		order[i] = i
	}
	slices.SortFunc(order, func(i, j int) int { return strings.Compare(plans[i].BranchID, plans[j].BranchID) })
	used := map[string]bool{}
	// Pass 1: keep a present branch's already recorded or active lineage when
	// no sibling in this call has claimed it yet.
	for _, i := range order {
		id := plans[i].BranchID
		lineage := s.lineages[id]
		if lineage != "" && !used[lineage] {
			used[lineage] = true
			plans[i].LineageID = lineage
			removeFree(lineage)
			continue
		}
		if lineage != "" {
			continue
		}
		b := s.active[id]
		if b == nil || b.plan.LineageID == "" {
			continue
		}
		lineage = b.plan.LineageID
		if used[lineage] {
			continue
		}
		heldByPresent := false
		for other, v := range s.lineages {
			if other != id && present[other] && v == lineage {
				heldByPresent = true
				break
			}
		}
		if heldByPresent {
			continue
		}
		used[lineage] = true
		s.lineages[id] = lineage
		plans[i].LineageID = lineage
		removeFree(lineage)
	}
	// Pass 2: give every remaining present branch a fresh or freed lineage
	// that has not been used in this call.
	for _, i := range order {
		if plans[i].LineageID != "" {
			continue
		}
		id := plans[i].BranchID
		lineage := ""
		for len(s.freeLineages) > 0 {
			candidate := s.freeLineages[0]
			s.freeLineages = s.freeLineages[1:]
			if used[candidate] {
				continue
			}
			lineage = candidate
			break
		}
		if lineage == "" {
			for {
				s.nextLineage++
				if s.nextLineage > 99 {
					return errors.New("exhausted portfolio lineage slots")
				}
				candidate := fmt.Sprintf("l%02d", s.nextLineage)
				if used[candidate] {
					continue
				}
				removeFree(candidate)
				lineage = candidate
				break
			}
		}
		used[lineage] = true
		s.lineages[id] = lineage
		plans[i].LineageID = lineage
	}
	if len(used) != len(plans) {
		return errors.New("duplicate portfolio lineage assignment")
	}
	return nil
}

func (s *scheduler) ranked() []*branch {
	out := slices.Collect(maps.Values(s.active))
	slices.SortFunc(out, rankBranches)
	return out
}

func (s *scheduler) slots() []string {
	limit := s.capacity
	if len(s.active) == 0 && s.allocated > 0 {
		limit = 1
	}
	var ids []string
	for i := 1; i <= limit && s.allocated+i <= 99; i++ {
		ids = append(ids, fmt.Sprintf("b%02d", s.allocated+i))
	}
	return ids
}

func (s *scheduler) checkAllocation(branches []proof.BlueprintBranch) error {
	if len(branches) == 0 || len(branches) > s.capacity {
		return errors.New("invalid active branch count")
	}
	var fresh []string
	for _, p := range branches {
		if s.active[p.BranchID] == nil {
			fresh = append(fresh, p.BranchID)
		}
	}
	slices.Sort(fresh)
	allowed := s.slots()
	if len(fresh) > len(allowed) || !slices.Equal(fresh, allowed[:len(fresh)]) {
		return errors.New("unallocated or retired branch")
	}
	return nil
}

// Give the best remaining branch twice the turn allowance when there is
// competition. Divide the remaining wall across still available epochs.
func (s *scheduler) allowance(id string, remaining time.Duration, epochs int) time.Duration {
	share := remaining / time.Duration(max(1, epochs))
	if len(s.active) > 1 && s.ranked()[0].id() != id {
		share /= 2
	}
	return share
}

// This is the only route to checkpoint elaboration and Vault harvesting.
// Parallel workers may settle in any order; even simultaneous winners and
// duplicate candidates have a deterministic first claimant.
func adjudicate(branches []*branch, visit func(*branch) error) error {
	ordered := slices.Clone(branches)
	slices.SortFunc(ordered, func(a, b *branch) int { return strings.Compare(a.id(), b.id()) })
	for _, b := range ordered {
		if err := visit(b); err != nil {
			return err
		}
	}
	return nil
}

func nodeByID(nodes []proof.BlueprintNode, id string) (proof.BlueprintNode, bool) {
	for _, n := range nodes {
		if n.NodeID == id {
			return n, true
		}
	}
	return proof.BlueprintNode{}, false
}

func byBranch(branches []proof.BlueprintBranch) map[string]proof.BlueprintBranch {
	out := make(map[string]proof.BlueprintBranch, len(branches))
	for _, b := range branches {
		out[b.BranchID] = b
	}
	return out
}

// Exclude prose, solver metadata, ordering of independent nodes and revision
// counters. A hash of those would let a cosmetic edit acknowledge a pivot.
func planNodesSHA256(b proof.BlueprintBranch) string {
	type executable struct {
		Statement, Tactic, Parent string
		Deps                      []string
	}
	nodes := map[string]executable{}
	for _, n := range b.Nodes {
		nodes[n.NodeID] = executable{strings.TrimSpace(n.LeanStatement), strings.TrimSpace(n.TacticFamily), n.ParentNodeID, n.Deps}
	}
	raw, _ := novelty.Canonical(nodes)
	return digest(raw)
}

func checkBinding(h proof.HintPlanBinding, before, after map[string]proof.BlueprintBranch) error {
	old, existed := before[h.BranchID]
	next, ok := after[h.BranchID]
	if !ok {
		return errors.New("binding names inactive branch")
	}
	for _, id := range h.NodeIDs {
		_, was := nodeByID(old.Nodes, id)
		if _, now := nodeByID(next.Nodes, id); !now && !(was && h.Action == "pivot_branch") {
			return errors.New("unbound hint node")
		}
	}
	switch h.Action {
	case "pivot_branch":
		changedSet := !maps.EqualFunc(before, after, func(_, _ proof.BlueprintBranch) bool { return true })
		if !existed || !changedSet && planNodesSHA256(old) == planNodesSHA256(next) {
			return errors.New("pivot_no_structural_change")
		}
	case "spawn_branch":
		if existed {
			return errors.New("spawn_existing_branch")
		}
	case "augment_constraints":
		for _, n := range next.Nodes {
			if len(h.NodeIDs) > 0 && !slices.Contains(h.NodeIDs, n.NodeID) {
				continue
			}
			prior, found := nodeByID(old.Nodes, n.NodeID)
			if !found || addedPremise(prior, n) {
				return nil
			}
		}
		return errors.New("augment_no_new_constraint")
	default:
		return proof.ErrInvalid
	}
	return nil
}

// Solver-only annotations are never assumptions. Accept a premise added
// to the actual Lean proposition only when the translator can establish it.
func addedPremise(old, next proof.BlueprintNode) bool {
	a, err := proof.TranslateSubLemma(old.FalsifySpec)
	if err != nil {
		return false
	}
	b, err := proof.TranslateSubLemma(next.FalsifySpec)
	if err != nil || len(b.Assumptions) <= len(a.Assumptions) {
		return false
	}
	if !slices.Equal(a.Variables, b.Variables) || !reflect.DeepEqual(a.Conclusion, b.Conclusion) {
		return false
	}
	matched := 0
	for _, premise := range b.Assumptions {
		if matched < len(a.Assumptions) && reflect.DeepEqual(a.Assumptions[matched], premise) {
			matched++
		}
	}
	return matched == len(a.Assumptions)
}

func validateHintBindings(previous []proof.BlueprintBranch, p proof.BlueprintPlan, delivered []string) error {
	before, after := byBranch(previous), byBranch(p.Branches)
	bound := map[string]bool{}
	for _, h := range p.HintPlanBindings {
		if !slices.Contains(delivered, h.HintID) || !slices.Contains(p.AcknowledgedHintIDs, h.HintID) {
			return errors.New("undelivered hint binding")
		}
		if err := checkBinding(h, before, after); err != nil {
			return err
		}
		bound[h.HintID] = true
	}
	for _, id := range p.AcknowledgedHintIDs {
		if !bound[id] {
			return errors.New("hint ACK without executable binding")
		}
	}
	return nil
}

// Namespace model IDs for graph/log identity, never for filenames. Branches
// may independently propose the same slug and eventually share one module.
func nodeID(branchID, id string) string { return branchID + ":" + id }

func plannedCheck(id string, n proof.BlueprintNode) proof.SubLemmaCheckSpec {
	spec := n.FalsifySpec
	spec.NodeID = nodeID(id, n.NodeID)
	return spec
}

func (b *branch) checkRevision(n proof.BlueprintNode) error {
	if !proofSlug.MatchString(n.NodeID) || n.NodeID == "target" || n.Depth < 1 || n.Depth > maxDepth || strings.TrimSpace(n.TacticFamily) == "" {
		return proof.ErrInvalid
	}
	old, exists := nodeByID(b.plan.Nodes, n.NodeID)
	if !exists {
		if n.Depth != 1 || n.ParentNodeID != "" && n.ParentNodeID != "target" {
			return errors.New("recursive children require split_sorry")
		}
		return nil
	}
	if old.Depth != n.Depth || old.ParentNodeID != n.ParentNodeID || n.NodeRevision < old.NodeRevision || old.LeanStatement != n.LeanStatement && n.NodeRevision == old.NodeRevision {
		return errors.New("stale or reparented blueprint revision")
	}
	return nil
}

func splitPlan(b *branch, parent string, children []proof.BlueprintNode) (proof.BlueprintBranch, error) {
	prior, found := nodeByID(b.plan.Nodes, parent)
	if !found && parent != "target" || prior.Depth >= maxDepth || b.splits[parent] >= 2 || len(children) < 2 || len(children) > 4 {
		return proof.BlueprintBranch{}, errors.New("invalid recursive split")
	}
	next := b.plan
	next.Nodes = slices.Clone(next.Nodes)
	for _, n := range children {
		if _, exists := nodeByID(next.Nodes, n.NodeID); exists || !proofSlug.MatchString(n.NodeID) || n.NodeID == "target" || n.ParentNodeID != parent || n.Depth != prior.Depth+1 || strings.TrimSpace(n.TacticFamily) == "" {
			return proof.BlueprintBranch{}, errors.New("invalid recursive child")
		}
		next.Nodes = append(next.Nodes, n)
		prior.Deps = append(slices.Clone(prior.Deps), n.NodeID)
	}
	for i, n := range next.Nodes {
		if n.NodeID == parent {
			next.Nodes[i] = prior
		}
	}
	return next, nil
}

func timestamp() string { return time.Now().UTC().Format(time.RFC3339Nano) }

func (e *proofEngine) newGraph() proof.ProofGraph {
	goal := e.problem.ChallengeDecl
	if goal == "" {
		goal = e.problem.TargetDecl
	}
	statement := strings.TrimSpace(string(e.challenge))
	decls, _ := paper.SolutionDeclarations(map[string][]byte{"Solution/Challenge.lean": e.challenge})
	for _, d := range decls {
		if d.Name == goal || d.Name == "Challenge."+goal {
			statement = strings.TrimSpace(strings.Join(strings.Split(string(e.challenge), "\n")[d.LineStart-1:d.LineEnd], "\n"))
			if _, body, ok := strings.Cut(statement, ":="); ok && d.Kind == "def" {
				statement = strings.TrimSpace(body)
			}
			break
		}
	}
	root := proof.ProofNode{LeanNode: proof.LeanNode{ID: "target", Name: e.problem.TargetDecl, Kind: "theorem", Deps: []string{}}, NodeRevision: 1, LeanStatementSHA256: digest([]byte(statement)), Status: "proposed", Critical: true, UpdatedUTC: timestamp()}
	return proof.ProofGraph{SchemaVersion: proof.ProofGraphSchema, Phase: e.mode, Nodes: []proof.ProofNode{root}}
}

func graphNode(g *proof.ProofGraph, id string) *proof.ProofNode {
	for i := range g.Nodes {
		if g.Nodes[i].ID == id {
			return &g.Nodes[i]
		}
	}
	return nil
}

func setNode(g *proof.ProofGraph, n proof.ProofNode) {
	if old := graphNode(g, n.ID); old != nil {
		*old = n
	} else {
		g.Nodes = append(g.Nodes, n)
	}
}

func (e *proofEngine) checkpoint(event string) error {
	e.graph.GraphVersion++
	e.graph.CheckpointEvent = event
	e.graph.MaxConcurrentLeanProcs = max(e.graph.MaxConcurrentLeanProcs, int(e.peak.Load()))
	if err := e.graph.Validate(); err != nil {
		return fmt.Errorf("%s: %w", event, err)
	}
	if err := e.writeJSON(graphPath, e.graph); err != nil {
		return err
	}
	if e.tools.published != nil {
		return e.tools.published(event)
	}
	return nil
}

func plannedNode(b string, n proof.BlueprintNode) proof.ProofNode {
	deps := make([]string, len(n.Deps))
	for i, id := range n.Deps {
		deps[i] = nodeID(b, id)
	}
	parent := "target"
	if n.Depth > 1 {
		parent = nodeID(b, n.ParentNodeID)
	}
	return proof.ProofNode{LeanNode: proof.LeanNode{ID: nodeID(b, n.NodeID), Name: n.NodeID, Kind: "lemma", Deps: deps}, NodeRevision: n.NodeRevision, LeanStatementSHA256: n.FalsifySpec.LeanStatementSHA256,
		BlueprintID: n.NodeID, ParentNodeID: parent, Depth: n.Depth, BranchID: b, Critical: n.Critical, Status: "proposed", UpdatedUTC: timestamp()}
}

// The Formalizer and Strategist share a revision stream, but only the
// Strategist defines the obligation. Reuse an exact latest screen (including
// a reverted edit); otherwise reserve a fresh revision for the planned type.
// Copy node slices so a preview never changes the active plan or split backup.
func (e *proofEngine) alignRevisions(plans []proof.BlueprintBranch) error {
	rows, err := readEvidenceLog[proof.SubLemmaScreenRecord](e.root, falsifyPath, "")
	if err != nil {
		return err
	}
	latest := map[[2]string]proof.SubLemmaScreenRecord{}
	for _, r := range rows {
		key := [2]string{r.BranchID, r.NodeID}
		if r.Validate() != nil || r.NodeRevision <= latest[key].NodeRevision {
			return errors.New("conflicting screen revision")
		}
		if r.Verdict == "falsified" && r.SchemaVersion == proof.SubLemmaScreenSchema {
			if err := proof.VerifyScreenReplay(e.root.Name(), e.policy, r); err != nil {
				return err
			}
		}
		latest[key] = r
	}
	for i, b := range plans {
		plans[i].Nodes = slices.Clone(b.Nodes)
		for j := range plans[i].Nodes {
			n := &plans[i].Nodes[j]
			r := latest[[2]string{b.BranchID, nodeID(b.BranchID, n.NodeID)}]
			if r.NodeRevision < n.NodeRevision {
				continue
			}
			rev := r.NodeRevision
			key := screenKey{b.BranchID, r.StatementRef}
			if n.FalsifySpec.LeanStatementSHA256 != r.LeanStatementSHA256 || r.Verdict == "falsified" && r.SchemaVersion == proof.SubLemmaScreenSchemaV1 {
				delete(e.screened, key)
				rev++
			} else {
				e.screened[screenKey{b.BranchID, r.StatementRef}] = r
			}
			n.NodeRevision, n.FalsifySpec.NodeRevision = rev, rev
		}
	}
	return nil
}

// A proposed plan is checked as a complete DAG before any ACK or dispatch.
// Historical attempts survive a pivot, but cannot satisfy new prerequisites.
func (e *proofEngine) planGraph(plans []proof.BlueprintBranch) (proof.ProofGraph, error) {
	return e.planGraphForSplit(plans, nil)
}

// A split only replaces one branch. Preserve unaffected sibling graph nodes
// (which may have advanced through Formalizer screens after the last commit)
// while fully validating and updating the split branch and target deps.
func (e *proofEngine) planGraphForSplit(plans []proof.BlueprintBranch, split *splitRequest) (proof.ProofGraph, error) {
	g := e.graph
	g.Nodes = slices.Clone(g.Nodes)
	root := graphNode(&g, "target")
	root.Deps = nil
	root.Status, root.UpdatedUTC = "active", timestamp()
	splitID := ""
	if split != nil {
		splitID = split.BranchID
	}
	for i := range g.Nodes {
		n := &g.Nodes[i]
		if n.BlueprintID == "" || n.Status == "pruned" || n.Status == "falsified" {
			continue
		}
		if split != nil && n.BranchID != "" && n.BranchID != splitID {
			continue
		}
		n.Status = "superseded"
	}
	for _, b := range plans {
		if split != nil && b.BranchID != splitID {
			for _, item := range b.Nodes {
				n := plannedNode(b.BranchID, item)
				if n.ParentNodeID == "target" {
					root.Deps = append(root.Deps, n.ID)
				}
			}
			continue
		}
		for _, item := range b.Nodes {
			if err := checkDependencies(b, item); err != nil {
				return g, err
			}
			n := plannedNode(b.BranchID, item)
			if old := graphNode(&g, n.ID); old != nil {
				if n.NodeRevision < old.NodeRevision || n.NodeRevision == old.NodeRevision && n.StatementRef() != old.StatementRef() {
					return g, errors.New("stale blueprint screen revision")
				}
				if old.Status == "pruned" {
					return g, errors.New("retired blueprint branch")
				}
				if n.StatementRef() == old.StatementRef() && old.Status == "falsified" {
					n.Status, n.ObstructionIDs = old.Status, old.ObstructionIDs
				}
			}
			if n.ParentNodeID == "target" {
				root.Deps = append(root.Deps, n.ID)
			}
			setNode(&g, n)
		}
	}
	return g, g.Validate()
}

func checkDependencies(b proof.BlueprintBranch, n proof.BlueprintNode) error {
	for _, id := range n.Deps {
		if _, ok := nodeByID(b.Nodes, id); !ok {
			return errors.New("unknown blueprint prerequisite")
		}
	}
	if n.Depth > 1 {
		parent, ok := nodeByID(b.Nodes, n.ParentNodeID)
		if !ok || !slices.Contains(parent.Deps, n.NodeID) {
			return errors.New("recursive prerequisite removed from parent")
		}
	}
	return nil
}

func (e *proofEngine) absorbObstructions() error {
	events, err := readEvidenceLog[proof.ObstructionEvent](e.root, obstructionPath, "")
	if err != nil {
		return err
	}
	if len(events) < e.observed {
		return errors.New("obstruction history regressed")
	}
	if len(events) == e.observed {
		return nil
	}
	rows, err := readEvidenceLog[proof.SubLemmaScreenRecord](e.root, falsifyPath, "")
	if err != nil {
		return err
	}
	screens, err := indexScreens(rows)
	if err != nil {
		return err
	}
	live, err := e.authorizedObstructions(e.graph, screens, events, false)
	if err != nil {
		return err
	}
	for _, event := range events[e.observed:] {
		if _, ok := live[event.ObstructionID]; !ok {
			// Undo only this event's durable projection. Independent stalls and
			// authenticated refutations on the same node must survive recovery.
			n := graphNode(&e.graph, event.NodeID)
			if n != nil && n.BranchID == event.BranchID && n.StatementRef() == event.StatementRef {
				n.ObstructionIDs = slices.DeleteFunc(n.ObstructionIDs, func(id string) bool { return id == event.ObstructionID })
				if len(n.ObstructionIDs) == 0 && (n.Status == "pruned" || n.Status == "falsified") {
					n.Status, n.UpdatedUTC = "superseded", timestamp()
				}
			}
			e.observed++
			continue
		}
		n := graphNode(&e.graph, event.NodeID)
		if n == nil {
			node := proof.ProofNode{LeanNode: proof.LeanNode{ID: event.NodeID, Name: event.NodeID, Kind: "lemma"}, BranchID: event.BranchID, Depth: 1, ParentNodeID: "target"}
			setNode(&e.graph, node)
			n = graphNode(&e.graph, event.NodeID)
		}
		if e.guard.Status == interrupted && n.BranchID == event.BranchID && (n.NodeRevision > event.NodeRevision || n.StatementRef() == event.StatementRef && slices.Contains(n.ObstructionIDs, event.ObstructionID)) {
			// A restored checkpoint may already include this event or a
			// superseding revision. Never attach an old link to the latter.
			e.observed++
			continue
		}
		if n.BranchID != event.BranchID || n.NodeRevision > event.NodeRevision || n.NodeRevision == event.NodeRevision && n.StatementRef() != event.StatementRef {
			return errors.New("conflicting obstruction identity")
		}
		if n.NodeRevision != event.NodeRevision {
			n.ObstructionIDs = nil
		}
		n.NodeRevision, n.LeanStatementSHA256 = event.NodeRevision, event.LeanStatementSHA256
		n.UpdatedUTC = timestamp()
		if !slices.Contains(n.ObstructionIDs, event.ObstructionID) {
			n.ObstructionIDs = append(n.ObstructionIDs, event.ObstructionID)
		}
		if event.Reason == "falsified" {
			n.Status = "falsified"
		} else if n.Status != "falsified" {
			n.Status = "pruned"
		}
		unmaterialize(n)
		e.observed++
		if err := e.checkpoint("obstruction:" + event.Reason); err != nil {
			return err
		}
	}
	return nil
}

func unmaterialize(n *proof.ProofNode) {
	n.File, n.LiveSourcePath, n.SourceSHA256 = "", "", ""
	n.Start, n.End, n.SorryCount = 0, 0, 0
}

// Only one mutable projection may own a Studio file key at a time. Remove
// it before handing files back to a writer. Vault bytes are immutable.
func (e *proofEngine) hideBranchSources() {
	for i := range e.graph.Nodes {
		n := &e.graph.Nodes[i]
		if strings.HasPrefix(n.LiveSourcePath, proofDir+"/.branches/") {
			unmaterialize(n)
			n.Status = "superseded"
			n.UpdatedUTC = timestamp()
		}
	}
}

func materialize(d paper.LeanDecl, src []byte, id, branchID, path string) proof.ProofNode {
	body := strings.Join(strings.Split(string(src), "\n")[d.LineStart-1:d.LineEnd], "\n")
	sorry, _ := verifier.ScanStaticForbidden(body)
	return proof.ProofNode{LeanNode: proof.LeanNode{ID: id, Name: d.Name, Kind: d.Kind, File: d.File, Start: d.LineStart, End: d.LineEnd}, LeanDeclID: d.Name, NodeRevision: 1, LeanStatementSHA256: digest([]byte(d.Signature)),
		BranchID: branchID, LiveSourcePath: path, SourceSHA256: digest(src), Status: "attempted", SorryCount: sorry, UpdatedUTC: timestamp()}
}

func (e *proofEngine) showAttempt(b *branch, files map[string][]byte) {
	e.hideBranchSources()
	decls, err := paper.SolutionDeclarations(files)
	if err != nil {
		return // incomplete syntax is not a materialized declaration
	}
	owned := map[string]string{}
	for _, n := range e.graph.Nodes {
		if n.VaultRef != "" && n.File != "" {
			owned[n.File] = n.SourceSHA256
		}
	}
	ids := map[string]string{}
	for _, d := range decls {
		id := "attempt:" + b.id() + ":" + d.SolutionKey()
		if v := graphNode(&e.graph, "vault:"+d.Name); v != nil && v.File == d.File && v.SourceSHA256 == digest(files[d.File]) {
			id = v.ID
		}
		ids[d.SolutionKey()] = id
	}
	for _, d := range decls {
		id := ids[d.SolutionKey()]
		if strings.HasPrefix(id, "vault:") {
			continue
		}
		n := materialize(d, files[d.File], id, b.id(), branchDir(b.id())+"/"+d.File)
		if prior := graphNode(&e.graph, id); prior != nil {
			n.NodeRevision = prior.NodeRevision
			if n.LeanStatementSHA256 != prior.LeanStatementSHA256 {
				n.NodeRevision++
			}
		}
		// Keep branch-local dependency identities even when the immutable
		// Vault owns this Studio key with different bytes.
		if sha := owned[d.File]; sha != "" && sha != n.SourceSHA256 {
			unmaterialize(&n)
		}
		for _, key := range d.Dependencies {
			n.Deps = append(n.Deps, ids[key])
		}
		setNode(&e.graph, n)
	}
}

func (e *proofEngine) showVault(v proof.VaultEntry) error {
	path := proofDir + "/lemma_vault/" + v.Slug + ".lean"
	src, err := e.pin.ReadFile(path, maxSource)
	if err != nil || digest(src) != v.SourceSHA256 {
		return proof.ErrUnsafePath
	}
	file := "Solution/Vault/" + v.Slug + ".lean"
	decls, err := paper.SolutionDeclarations(map[string][]byte{file: src})
	if err != nil {
		return err
	}
	for _, d := range decls {
		if d.Name != v.Decl {
			continue
		}
		n := materialize(d, src, "vault:"+v.Decl, v.BranchID, path)
		n.Status, n.VaultRef = "verified", v.Slug
		// A partial sibling may already be projected when this key is
		// harvested for the first time, before the next showAttempt.
		for i := range e.graph.Nodes {
			prior := &e.graph.Nodes[i]
			if prior.File == file && prior.SourceSHA256 != n.SourceSHA256 && strings.HasPrefix(prior.ID, "attempt:") {
				unmaterialize(prior)
			}
		}
		setNode(&e.graph, n)
		return nil
	}
	return errors.New("missing verified Vault theorem span")
}

func (e *proofEngine) finalGraph(files map[string][]byte, target string) (proof.ProofGraph, error) {
	g, err := importGraph(files, target)
	if err != nil {
		return g, err
	}
	g.GraphVersion, g.CheckpointEvent = e.graph.GraphVersion+1, "proof_verified"
	g.MaxConcurrentLeanProcs = max(e.graph.MaxConcurrentLeanProcs, int(e.peak.Load()))
	for _, n := range e.graph.Nodes {
		unmaterialize(&n)
		if n.Status != "pruned" && n.Status != "falsified" {
			n.Status = "superseded"
			n.UpdatedUTC = timestamp()
		}
		g.Nodes = append(g.Nodes, n)
	}
	return g, g.Validate()
}
