package pipeline

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"
	"unicode/utf8"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

func branchDir(id string) string { return proofDir + "/.branches/" + id }

func (e *proofEngine) updatePeak(n int) {
	for peak := e.peak.Load(); int(peak) < n; peak = e.peak.Load() {
		if e.peak.CompareAndSwap(peak, int32(n)) {
			return
		}
	}
}

// Count actual processes in the controller's tree, not semaphore slots or
// threads. ToolProxy also reports its synchronous before/after RPC samples.
func leanProcesses() int {
	pending := []string{strconv.Itoa(os.Getpid())}
	seen := map[string]bool{}
	count := 0
	for len(pending) > 0 {
		pid := pending[0]
		pending = pending[1:]
		if seen[pid] {
			continue
		}
		seen[pid] = true
		path := "/proc/" + pid
		name, err := os.ReadFile(path + "/comm")
		if err != nil {
			continue
		}
		if strings.TrimSpace(string(name)) == "lean" {
			count++
		}
		threads, _ := os.ReadDir(path + "/task")
		for _, t := range threads {
			data, _ := os.ReadFile(path + "/task/" + t.Name() + "/children")
			pending = append(pending, strings.Fields(string(data))...)
		}
	}
	return count
}

func (e *proofEngine) monitorLean(ctx context.Context) func() {
	watch, cancel := context.WithCancel(ctx)
	done := make(chan struct{})
	go func() {
		defer close(done)
		tick := time.NewTicker(100 * time.Millisecond)
		defer tick.Stop()
		for {
			select {
			case <-watch.Done():
				return
			case <-tick.C:
				e.updatePeak(leanProcesses())
			}
		}
	}()
	return func() { cancel(); <-done }
}

func (e *proofEngine) screenOptions(b *branch) proof.HelperScreenOptions {
	o := proof.HelperScreenOptions{RunRoot: e.root.Name(), BranchID: b.id(), Falsifier: e.falsifier, Planned: map[string]proof.StatementRef{}, TargetDecl: e.problem.TargetDecl, TargetStatementSHA256: e.graph.Nodes[0].LeanStatementSHA256}
	for _, n := range b.plan.Nodes {
		o.Planned["Solution.Vault."+n.NodeID+".fact"] = plannedCheck(b.id(), n).StatementRef
	}
	return o
}

func (e *proofEngine) proxy(role string, o proof.HelperScreenOptions) (*proof.ToolProxy, error) {
	return proof.NewToolProxy(proof.ToolProxyOptions{Role: role, TrustDir: e.auth.TrustDir, ChallengeSHA256: e.problem.ChallengeSHA256, Screen: o, Budget: e.tools.budget})
}

// Domain A never receives the live run root. Hold the branch pin and the
// proxy through worker exit, then cancel, drain and reap the MCP namespace.
func (e *proofEngine) withProxy(ctx context.Context, req runnerRequest, o proof.HelperScreenOptions) ([]byte, error) {
	proxy, err := e.proxy(req.Role, o)
	if err != nil {
		return nil, err
	}
	defer proxy.Close()
	dir, err := os.MkdirTemp("", "ar-proof-socket-")
	if err != nil {
		return nil, err
	}
	defer os.Remove(dir)
	socket, err := proxy.Listen(dir)
	if err != nil {
		return nil, err
	}
	serve, cancel := context.WithCancel(ctx)
	done := make(chan error, 1)
	go func() { done <- socket.Serve(serve) }()
	req.ToolSocket = socket.Path()
	raw, err := e.callRunner(ctx, req)
	cancel()
	serveErr := <-done
	if errors.Is(serveErr, context.Canceled) || errors.Is(serveErr, context.DeadlineExceeded) {
		serveErr = nil
	}
	e.updatePeak(proxy.PeakLeanProcesses())
	if closeErr := errors.Join(serveErr, socket.Close()); closeErr != nil {
		return nil, closeErr
	}
	return raw, err
}

func (e *proofEngine) evidence() (map[string][]byte, error) {
	out := map[string][]byte{admission.ChallengePath: e.challenge}
	for _, name := range []string{falsifyPath, obstructionPath} {
		data, err := readProofLog(e.root, name)
		if err != nil {
			return nil, err
		}
		out[name] = data
	}
	for _, path := range []string{admission.ProblemPath, admission.ExtractsPath, graphPath, guardPath, vaultPath, blueprintPath, tracePath} {
		data, err := e.pin.ReadFile(path, maxSource)
		if errors.Is(err, fs.ErrNotExist) && (path == blueprintPath || path == tracePath) {
			continue
		}
		if err != nil {
			return nil, err
		}
		out[path] = data
	}
	// The exact in-memory snapshot, not hints arriving mid-turn, is injected.
	raw, err := novelty.Canonical(e.inbox)
	out[hintInbox] = raw
	return out, err
}

const formalizerTask = `Prove the immutable problem.json target from 01_intake/Challenge.lean. Use ar_tools for local Lean goals, diagnostics and loogle-local. Follow hints_inbox.json and your active blueprint, never use refuted obligations. Write only Solution/*.lean and Solution/Vault/*.lean. Name planned helpers after node_id. A self-contained Vault module <slug>.lean must import Challenge, use namespace Solution.Vault.<slug>, and prove theorem fact of the exact planned proposition. For an unplanned Fast Pass module separately propose its obligation on a line '-- vault-obligation: <Lean proposition>'. Leave useful partial progress if blocked. Return {}.`

type formalTurn struct {
	req       runnerRequest
	screen    proof.HelperScreenOptions
	pin       *proof.PinnedDir
	allowance time.Duration
}

func (e *proofEngine) prepareBranch(b *branch) error {
	if pin := e.branchPins[b.id()]; pin != nil {
		if err := pin.Verify(); err != nil {
			return err
		}
	}
	idx, err := proof.VerifyVault(e.root.Name(), e.problem.ChallengeSHA256)
	if err != nil {
		return err
	}
	b.vendored = map[string]string{}
	for _, v := range idx.Entries {
		b.vendored["Solution/Vault/"+v.Slug+".lean"] = v.SourceSHA256
	}
	if err := proof.VendorVaultIntoBranch(e.root.Name(), b.id()); err != nil {
		return err
	}
	if e.branchPins[b.id()] == nil {
		pin, err := proof.PinDir(filepath.Join(e.root.Name(), branchDir(b.id()), "Solution"))
		if err != nil {
			return err
		}
		e.branchPins[b.id()] = pin
	}
	for _, n := range b.plan.Nodes {
		node := graphNode(&e.graph, nodeID(b.id(), n.NodeID))
		if node.Status == "proposed" {
			node.Status, node.UpdatedUTC = "active", timestamp()
		}
	}
	return e.checkpoint("formalizer_start:" + b.id())
}

// Snapshot a whole cohort before dispatch. Planning checkpoints may run
// concurrently, but cannot mutate any request or its screening bindings.
func (e *proofEngine) prepareTurns(ctx context.Context, branches []*branch) ([]formalTurn, error) {
	e.hideBranchSources()
	for _, b := range branches {
		if err := e.prepareBranch(b); err != nil {
			return nil, err
		}
	}
	evidence, err := e.evidence()
	if err != nil {
		return nil, err
	}
	deadline, _ := ctx.Deadline()
	var turns []formalTurn
	for _, b := range branches {
		rw := filepath.Join(e.root.Name(), branchDir(b.id()), "Solution")
		req := runnerRequest{Role: "formalizer", Family: e.problem.ProverFamily, RWDir: rw, Evidence: maps.Clone(evidence), Task: formalizerTask + " Branch: " + b.id() + "."}
		share := time.Until(deadline)
		if b.id() != fastPass {
			share = e.schedule.allowance(b.id(), share, e.problem.BudgetCap.MaxWaves-e.guard.WavesCompleted+1)
		}
		turns = append(turns, formalTurn{req, e.screenOptions(b), e.branchPins[b.id()], share})
	}
	return turns, nil
}

func (e *proofEngine) formalize(ctx context.Context, t formalTurn) error {
	if err := t.pin.Verify(); err != nil {
		return err
	}
	_, err := e.withProxy(ctx, t.req, t.screen)
	if pinErr := t.pin.Verify(); pinErr != nil {
		return pinErr
	}
	return err
}

func (e *proofEngine) runBranches(ctx context.Context, branches []*branch) error {
	turns, err := e.prepareTurns(ctx, branches)
	if err != nil {
		return err
	}
	workers, cancel := context.WithCancel(ctx)
	defer cancel()
	done := make(chan error, len(turns))
	for _, t := range turns {
		go func() {
			turn, stop := context.WithTimeout(workers, t.allowance)
			defer stop()
			err := e.formalize(turn, t)
			if e.mode != fastPass && errors.Is(err, context.DeadlineExceeded) {
				err = nil
			}
			done <- err
		}()
	}
	// Always drain every Wait, including on a sibling's transport failure.
	err = e.waitTurns(workers, cancel, done, len(turns))
	if logErr := e.absorbObstructions(); logErr != nil {
		return logErr
	}
	for _, b := range branches {
		if check := e.checkpoint("formalizer_end:" + b.id()); check != nil {
			return check
		}
	}
	if err != nil {
		return err
	}
	return ctx.Err()
}

// Interactive MCP may discover a counterexample while a long model turn
// is still active. Publish it now, not just at the later batch barrier.
func (e *proofEngine) waitTurns(ctx context.Context, cancel context.CancelFunc, done <-chan error, n int) error {
	poll := time.NewTicker(min(e.options.PollInterval, 250*time.Millisecond))
	defer poll.Stop()
	var failure error
	var hintSize, obsSize int64 = -1, -1
	for n > 0 {
		var err error
		select {
		case err = <-done:
			n--
		case <-poll.C:
			if failure != nil || ctx.Err() != nil {
				continue
			}
			if st, statErr := inspect(e.root, obstructionPath); statErr != nil {
				err = statErr
			} else if st.Size() != obsSize {
				obsSize = st.Size()
				err = e.absorbObstructions()
			}
			if err == nil && e.mode == portfolio {
				if st, statErr := inspect(e.root, hintLog); statErr != nil {
					err = statErr
				} else if st.Size() != hintSize {
					hintSize = st.Size()
					err = e.triage(ctx)
				}
			}
		}
		if err != nil {
			cancel()
			failure = errors.Join(failure, err)
		}
	}
	return failure
}

type branchResult struct {
	observation
	files map[string][]byte
}

func branchScan(files map[string][]byte, vendored map[string]string) screen {
	var result screen
	for name, data := range files {
		if vendored[name] != "" && digest(data) == vendored[name] {
			continue
		} // controller copies are not a first attempt
		count, bad := verifier.ScanStaticForbidden(string(data))
		result.sorry += count
		result.forbidden = append(result.forbidden, bad...)
		if len(strings.TrimSpace(string(data))) > 0 {
			result.fingerprint = "nonempty"
		}
	}
	if result.fingerprint != "" {
		result.fingerprint, _ = solutionDigest(files)
	}
	return result
}

func (e *proofEngine) gate(ctx context.Context, b *branch) (map[string][]byte, error) {
	pin := e.branchPins[b.id()]
	if err := pin.Verify(); err != nil {
		return nil, err
	}
	screen := e.tools.screen
	if screen == nil {
		screen = proof.ScreenFileHelpersBeforeElaboration
	}
	out, err := screen(ctx, e.screenOptions(b))
	if pinErr := pin.Verify(); pinErr != nil {
		return nil, pinErr
	}
	if logErr := e.absorbObstructions(); logErr != nil {
		return nil, logErr
	}
	if err != nil {
		return nil, err
	}
	return out.Files, nil
}

func (e *proofEngine) batch(ctx context.Context, b *branch, harvestOnly bool) (branchResult, error) {
	var r branchResult
	files, err := e.gate(ctx, b)
	if err == nil {
		// Keep the last completed scan for stall accounting if the wall
		// expires during a later repair or Vault check. Do not expose the
		// candidate to winner selection until all gates have finished.
		r.scan = branchScan(files, b.vendored)
		if !harvestOnly {
			files, err = e.apollo(ctx, b, files, &r)
		}
	}
	if err == nil {
		err = e.harvestHelpers(ctx, b, files, &r)
	}
	if errors.Is(err, proof.ErrHelperFalsified) {
		r.scan = screen{}
		// A refuted unplanned helper blocks elaboration, not necessarily
		// the entire strategy. Only critical nodes authorize immediate pruning.
		for _, n := range e.graph.Nodes {
			if n.BranchID == b.id() && n.Status == "falsified" && n.Critical {
				b.pruneReason = "critical_node_falsified"
			}
		}
		r.messages = append(r.messages, proof.ErrHelperFalsified.Error())
		return r, e.checkpoint("helper_falsified:" + b.id())
	}
	if err != nil {
		return r, err
	}
	r.files = files
	e.showAttempt(b, files)
	return r, e.checkpoint("checkpoint:" + b.id())
}

func (e *proofEngine) apollo(ctx context.Context, b *branch, files map[string][]byte, r *branchResult) (map[string][]byte, error) {
	repair := e.tools.repair
	if repair == nil {
		repair = proof.RepairBranchFile
	}
	for _, path := range slices.Sorted(maps.Keys(files)) {
		count, _ := verifier.ScanStaticForbidden(string(files[path]))
		if count == 0 {
			continue
		}
		// RepairBranchFile screens a second time inside the batch boundary
		// and elaborates only its own immutable, screened snapshot.
		bounded, cancel := context.WithTimeout(ctx, 90*time.Second)
		fix, err := repair(bounded, proof.BranchRepairOptions{Screen: e.screenOptions(b), Budget: e.tools.budget, Target: path, ChallengeSHA256: e.problem.ChallengeSHA256})
		cancel()
		if logErr := e.absorbObstructions(); logErr != nil {
			return nil, logErr
		}
		if errors.Is(err, proof.ErrHelperFalsified) || errors.Is(err, proof.ErrUnsafePath) || ctx.Err() != nil {
			return nil, errors.Join(err, ctx.Err())
		}
		if err != nil {
			r.messages = append(r.messages, err.Error())
		} else if fix.PartialProgress || fix.CompiledOK {
			if err := e.applyRepair(b, path, files[path], fix); err != nil {
				return nil, err
			}
		}
		files, err = e.gate(ctx, b)
		if err != nil {
			return nil, err
		}
		r.scan = branchScan(files, b.vendored)
		e.showAttempt(b, files)
		if err := e.checkpoint("apollo:" + b.id()); err != nil {
			return nil, err
		}
	}
	return files, nil
}

func (e *proofEngine) applyRepair(b *branch, path string, before []byte, fix proof.BranchRepairResult) error {
	name := branchDir(b.id()) + "/" + path
	raw, err := e.pin.ReadFile(name, maxSource)
	if err != nil || digest(raw) != fix.InputSHA256 || digest(before) != fix.InputSHA256 || !fix.SandboxEnforced || len(fix.Source) == 0 {
		return proof.ErrUnsafePath
	}
	count, bad := verifier.ScanStaticForbidden(string(fix.Source))
	if count != fix.SorryAfter || count >= fix.SorryBefore || len(bad) > 0 {
		return proof.ErrInvalid
	}
	e.hideBranchSources()
	if err := e.checkpoint("apollo_apply:" + b.id()); err != nil {
		return err
	}
	return e.pin.WriteAtomic(name, fix.Source)
}

// The expected type never comes from the declaration being audited. A Fast
// Pass proposal is separate from the theorem so it survives a timed-out turn;
// a portfolio worker cannot override the Strategist's obligation this way.
func vaultCandidate(b *branch, path string, src []byte) (proof.VaultCandidate, bool) {
	const prefix = "Solution/Vault/"
	if !strings.HasPrefix(path, prefix) || !strings.HasSuffix(path, ".lean") {
		return proof.VaultCandidate{}, false
	}
	slug := strings.TrimSuffix(strings.TrimPrefix(path, prefix), ".lean")
	if !proofSlug.MatchString(slug) {
		return proof.VaultCandidate{}, false
	}
	n, ok := nodeByID(b.plan.Nodes, slug)
	statement := n.LeanStatement
	if !ok && b.id() == fastPass {
		for line := range strings.SplitSeq(string(src), "\n") {
			if text, found := strings.CutPrefix(line, "-- vault-obligation: "); found {
				statement = strings.TrimSpace(text)
				break
			}
		}
	}
	if statement == "" || strings.Contains(statement, "--") || strings.Contains(statement, "/-") {
		return proof.VaultCandidate{}, false
	}
	// Keep a multiline type inside one expression, not a new declaration.
	statement = strings.ReplaceAll(strings.ReplaceAll(statement, "\r", ""), "\n", "\n  ")
	stub := "import Challenge\ndef V6Expected : Prop := (" + statement + ")\n"
	return proof.VaultCandidate{BranchID: b.id(), Slug: slug, Decl: "Solution.Vault." + slug + ".fact", ExpectedType: []byte(stub)}, true
}

func (e *proofEngine) harvestHelpers(ctx context.Context, b *branch, files map[string][]byte, result *branchResult) error {
	harvest := e.tools.harvest
	if harvest == nil {
		harvest = proof.HarvestVault
	}
	for _, path := range slices.Sorted(maps.Keys(files)) {
		c, ok := vaultCandidate(b, path, files[path])
		if !ok {
			continue
		}
		if n, _ := verifier.ScanStaticForbidden(string(files[path])); n != 0 {
			continue
		}
		// Never let an edit made without MCP slip through the Vault path.
		screened, err := e.gate(ctx, b)
		if err != nil {
			return err
		}
		if digest(screened[path]) != digest(files[path]) {
			return errRotated
		}
		c.Options = e.opts
		entry, fresh, err := harvest(ctx, e.root.Name(), e.tools.budget, c)
		if errors.Is(err, proof.ErrUnsafePath) || ctx.Err() != nil {
			return errors.Join(err, ctx.Err())
		}
		if err != nil {
			result.messages = append(result.messages, err.Error())
		} else {
			if hash := digest(screened[path]); hash != entry.OriginalSHA256 && hash != entry.SourceSHA256 {
				return errRotated
			}
			if fresh {
				result.newCredit++
			}
			if err := e.showVault(entry); err != nil {
				return err
			}
		}
		if err := e.checkpoint("vault_verify:" + b.id()); err != nil {
			return err
		}
	}
	return nil
}

type splitRequest struct {
	BranchID    string   `json:"branch_id"`
	Parent      string   `json:"parent_node_id"`
	Depth       int      `json:"parent_depth"`
	File        string   `json:"target_file"`
	Line        int      `json:"sorry_line"`
	Column      int      `json:"column"`
	Goal        string   `json:"plain_goal"`
	Hypotheses  []string `json:"local_hypotheses"`
	Diagnostics []string `json:"lean_diagnostics"`
}

var sorrySite = regexp.MustCompile(`\b(?:sorry|admit)\b`)

func splitTarget(b *branch, files map[string][]byte, target string) *splitRequest {
	decls, err := paper.SolutionDeclarations(files)
	if err != nil {
		return nil
	}
	var chosen *splitRequest
	for _, d := range decls {
		id, depth := "", 0
		if d.Name == target || strings.HasSuffix(d.Name, "."+target) {
			id = "target"
		}
		for _, n := range b.plan.Nodes {
			if d.Name == n.NodeID || strings.HasSuffix(d.Name, "."+n.NodeID) || d.Name == "Solution.Vault."+n.NodeID+".fact" {
				id, depth = n.NodeID, n.Depth
				break
			}
		}
		if id == "" || depth >= maxDepth || b.splits[id] >= 2 || chosen != nil && chosen.Depth >= depth {
			continue
		}
		raw := string(files[d.File])
		lines := strings.Split(verifier.StripLeanCommentsAndStrings(raw), "\n")
		original := strings.Split(raw, "\n")
		for line := d.LineStart; line <= d.LineEnd && line <= len(lines); line++ {
			if !sorrySite.MatchString(lines[line-1]) {
				continue
			}
			pos := sorrySite.FindStringIndex(original[line-1])
			if pos == nil {
				continue
			}
			chosen = &splitRequest{BranchID: b.id(), Parent: id, Depth: depth, File: d.File, Line: line, Column: 1 + utf8.RuneCountInString(original[line-1][:pos[0]])}
			break
		}
	}
	return chosen
}

func mcpPayload(raw []byte) (json.RawMessage, error) {
	var data struct {
		Failed  bool            `json:"isError"`
		Payload json.RawMessage `json:"structuredContent"`
		Content []struct {
			Text string `json:"text"`
		} `json:"content"`
	}
	if json.Unmarshal(raw, &data) != nil || data.Failed {
		return nil, errors.New("Lean query failed")
	}
	if len(data.Payload) == 0 && len(data.Content) > 0 {
		data.Payload = []byte(data.Content[0].Text)
	}
	return data.Payload, nil
}

func decodeGoal(raw []byte, q *splitRequest) error {
	payload, err := mcpPayload(raw)
	if err != nil {
		return err
	}
	var goals struct {
		Goals []string `json:"goals"`
	}
	if json.Unmarshal(payload, &goals) != nil || len(goals.Goals) == 0 {
		return errors.New("no Lean goal at sorry")
	}
	local, goal, ok := strings.Cut(goals.Goals[0], "⊢")
	if !ok || strings.TrimSpace(goal) == "" {
		return errors.New("missing Lean goal conclusion")
	}
	q.Goal = strings.TrimSpace(goal)
	for line := range strings.SplitSeq(local, "\n") {
		if s := strings.TrimSpace(line); s != "" {
			q.Hypotheses = append(q.Hypotheses, s)
		}
	}
	return nil
}

func (e *proofEngine) captureGoal(ctx context.Context, o proof.HelperScreenOptions, q *splitRequest) (err error) {
	proxy, err := e.proxy("formalizer", o)
	if err != nil {
		return err
	}
	defer func() { e.updatePeak(proxy.PeakLeanProcesses()); err = errors.Join(err, proxy.Close()) }()
	raw, err := proxy.Dispatch(ctx, proof.ToolRequest{Tool: "lean_goal", Arguments: map[string]any{"file_path": q.File, "line": q.Line, "column": q.Column, "format": "text"}})
	if err != nil {
		return err
	}
	if err = decodeGoal(raw, q); err != nil {
		return err
	}
	diagnostics, err := proxy.Dispatch(ctx, proof.ToolRequest{Tool: "lean_diagnostic_messages", Arguments: map[string]any{"file_path": q.File}})
	if err != nil {
		return err
	}
	payload, err := mcpPayload(diagnostics)
	if err != nil {
		return err
	}
	var result struct {
		Items []struct {
			Severity string   `json:"severity"`
			Tags     []string `json:"lean_tags"`
			Text     string   `json:"message"`
		} `json:"items"`
	}
	if json.Unmarshal(payload, &result) != nil {
		return proof.ErrInvalid
	}
	for _, d := range result.Items {
		if d.Severity != "error" {
			continue
		}
		slices.Sort(d.Tags)
		q.Diagnostics = append(q.Diagnostics, fmt.Sprintf("%s %s", strings.Join(d.Tags, ","), d.Text))
	}
	return nil
}

func (e *proofEngine) decompose(ctx context.Context, branches []*branch, results epochResults) error {
	capture := e.tools.goal
	if capture == nil {
		capture = e.captureGoal
	}
	return adjudicate(branches, func(b *branch) error {
		r := results[b]
		if r == nil || b.pruneReason != "" || e.schedule.active[b.id()] != b || r.scan.sorry == 0 || b.lastSplitEpoch == e.guard.WavesCompleted {
			return nil
		}
		q := splitTarget(b, r.files, e.problem.TargetDecl)
		if q == nil {
			return nil
		}
		if err := capture(ctx, e.screenOptions(b), q); err != nil {
			if errors.Is(err, proof.ErrHelperFalsified) || errors.Is(err, proof.ErrUnsafePath) || ctx.Err() != nil {
				return err
			}
			r.messages = append(r.messages, err.Error())
			return nil
		}
		if strings.TrimSpace(q.Goal) == "" {
			return proof.ErrInvalid
		}
		r.messages = append(r.messages, q.Diagnostics...)
		b.lastSplitEpoch = e.guard.WavesCompleted
		return e.strategize(ctx, "split_sorry", q)
	})
}

// Each worker supplies cumulative, confirmed completions. In particular,
// hc-space --bg exiting successfully is NOT a completion of the Herdr task.
type worker struct {
	completed func(context.Context) (int, error)
	exited    <-chan struct{}
	stop      func() error
}

func (w worker) ended() bool {
	select {
	case <-w.exited:
		return true
	default:
		return false
	}
}

// Test workers publish this record by atomic rename. With no record, a
// long-running worker is still in its first wave regardless of poll count.
type WaveState struct {
	WavesCompleted int `json:"waves_completed"`
}

func waveRecord(root *os.Root) (int, error) {
	b, err := read(root, wavePath, 4096)
	if errors.Is(err, fs.ErrNotExist) {
		return 0, nil
	}
	var state WaveState
	if err != nil || novelty.Decode(b, &state) != nil || state.WavesCompleted < 0 {
		return 0, errors.New("invalid worker wave record")
	}
	return state.WavesCompleted, nil
}

func localWorker(root *os.Root, command string) (worker, error) {
	// Only the explicit CLI test override is a shell program. No run field,
	// path or metadata is interpolated into it.
	cmd := exec.Command("/bin/sh", "-c", command)
	cmd.Dir = root.Name()
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	if err := cmd.Start(); err != nil {
		return worker{}, err
	}
	exit := make(chan struct{})
	killGroup := sync.OnceValue(func() error {
		err := syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
		if errors.Is(err, syscall.ESRCH) {
			return nil
		}
		return err
	})
	go func() {
		_ = cmd.Wait()
		// Reap descendants immediately on natural exit. Never defer a signal
		// to a released group ID until after a potentially long verification.
		_ = killGroup()
		close(exit)
	}()
	return worker{
		completed: func(context.Context) (int, error) { return waveRecord(root) },
		exited:    exit,
		stop: func() error {
			if err := killGroup(); err != nil {
				return err
			}
			<-exit
			return nil
		},
	}, nil
}

func (r *run) verifierOptions(leanRoot string) verifier.Options {
	p := r.problem
	path := func(rel string) string { return filepath.Join(r.root.Name(), rel) }
	return verifier.Options{
		Clearance: novelty.Config{PolicyPath: r.policyPath, ClearancePath: path(admission.ClearancePath), ProverFamily: p.ProverFamily, Domain: p.DomainProfile},
		Track:     p.Track, ProblemID: p.ProblemID, TargetDecl: p.TargetDecl, ChallengeDecl: p.ChallengeDecl,
		ChallengePath: path(admission.ChallengePath), SolutionPath: path(solutionDir), LeanRoot: leanRoot,
	}
}
