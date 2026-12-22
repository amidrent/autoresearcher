package proof

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
)

// Fake only the authenticated CLI boundary and wall clock. Reservation,
// locking, signing, file publication, accounting and recovery are production.
type colabRig struct {
	c                                       *ColabCUController
	mu                                      sync.Mutex
	now                                     time.Time
	balance, rate                           int64
	assignments                             int
	usageErr, stopErr, sessionsErr, initErr bool
	sessions                                string
	newFailure                              []string
	calls, gpus                             []string
	payloads                                [][]byte
	batches                                 [][]string
	preNew                                  *InflightSession
	protocolErr                             error
}

func newColabRig(t *testing.T, host, id string) *colabRig {
	t.Helper()
	root := t.TempDir()
	auth := testAuthority(t)
	must(t, InitProofLogs(root))
	for _, event := range []RunLedgerEntry{{RunID: id, Event: "contributor_enrolled", Family: "openai", Role: "formalizer"}, {RunID: id, Event: "epoch_reserved", Epoch: 1, Role: "blueprint_portfolio"}} {
		_, err := AppendRunLedger(root, auth, event)
		must(t, err)
	}
	return colabRigForRun(t, host, id, root, auth)
}

func colabRigForRun(t *testing.T, host, id, root string, auth Authority) *colabRig {
	t.Helper()
	if host == "" {
		host = t.TempDir()
	}
	repo, err := filepath.Abs("../..")
	must(t, err)
	c, err := NewColabCUController(ColabOptions{RunRoot: root, RepoRoot: repo, Stage4Mode: "blueprint_portfolio", Problem: admission.Problem{Mode: admission.Standard, RunID: id, ProblemID: "problem-12345678"}, AllowColabProver: true, Epoch: 1, Authority: auth})
	must(t, err)
	c.stateDir = host
	c.matrix, err = LoadColabRuntimeMatrix()
	must(t, err)
	r := &colabRig{c: c, balance: 120000, now: colabTime("2026-12-01T12:00:00Z"), sessions: "[colab] Pruned 1 stale local session(s).\n[colab] No active sessions found on server.\n"}
	c.now = func() time.Time { r.mu.Lock(); defer r.mu.Unlock(); return r.now }
	c.invoke = r.invoke
	t.Cleanup(func() {
		if c.active != nil {
			_ = c.Close()
		}
		if r.protocolErr != nil {
			t.Error(r.protocolErr)
		}
	})
	return r
}

func (r *colabRig) advance(d time.Duration) { r.mu.Lock(); defer r.mu.Unlock(); r.now = r.now.Add(d) }
func (r *colabRig) invoke(ctx context.Context, op string, args ...string) ([]byte, error) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.calls = append(r.calls, op)
	fail := func(msg string) ([]byte, error) { r.protocolErr = errors.New(msg); return nil, r.protocolErr }
	if _, ok := ctx.Deadline(); !ok || ctx.Err() != nil {
		return fail("missing deadline or canceled CLI context")
	}
	if op != "usage" && op != "sessions" && (len(args) < 2 || args[0] != "-s" || !sessionPattern.MatchString(args[1])) {
		return fail("unscoped Colab operation")
	}
	switch op {
	case "new":
		if len(args) != 4 || args[2] != "--gpu" {
			return fail("GPU selection")
		}
		r.gpus = append(r.gpus, args[3])
		d, err := openStage(r.c.opts.RunRoot, false)
		if err != nil {
			return fail("missing stage")
		}
		defer d.Close()
		state, err := loadCUState(d)
		if err != nil || state.InflightSession == nil {
			return fail("new preceded fsynced reservation")
		}
		r.preNew = state.InflightSession
		raw, err := os.ReadFile(filepath.Join(r.c.stateDir, leaseDir, args[1]+".json"))
		var lease colabLease
		if err != nil || Decode(raw, &lease) != nil || lease.State != "creating" || !lease.matches(r.preNew) {
			return fail("new preceded creating lease")
		}
		if other, err := r.c.acquire(true); !errors.Is(err, ErrColabBusy) {
			if other != nil {
				other.close()
			}
			return fail("host lock not held over new")
		}
		if len(r.newFailure) > 0 {
			msg := r.newFailure[0]
			r.newFailure = r.newFailure[1:]
			return []byte(msg), errors.New("rejected")
		}
	case "usage":
		if r.usageErr {
			return nil, errors.New("usage failed")
		}
		return []byte(fmt.Sprintf("Current balance: %d.%03d compute units\nUsage rate: %d.%03d/hr\nActive assignments: %d\n", r.balance/1000, r.balance%1000, r.rate/1000, r.rate%1000, r.assignments)), nil
	case "stop":
		if r.stopErr {
			return nil, errors.New("absent")
		}
	case "sessions":
		if r.sessionsErr {
			return nil, errors.New("unknown")
		}
		return []byte(r.sessions), nil
	case "exec":
		if len(args) != 6 || args[2] != "--timeout" || args[4] != "-f" {
			return fail("exec must use --timeout and -f")
		}
		src, err := os.ReadFile(args[5])
		if err != nil {
			return fail("missing script")
		}
		timeouts := r.c.matrix.Transport.SubcommandTimeoutsSec
		if string(src) == "generate(AR_STATE)\n" {
			if args[3] != strconv.FormatInt(timeouts.ExecGenerate, 10) {
				return fail("exec_generate timeout mismatch")
			}
			return nil, nil
		}
		if args[3] != strconv.FormatInt(timeouts.ExecInit, 10) {
			return fail("exec_init timeout mismatch")
		}
		_, script, found := bytes.Cut(src, []byte{'\n'})
		if !found || digest(script) != ColabWorkerScriptSHA256 || !bytes.Contains(src, []byte(r.c.matrix.Models[r.c.matrix.Tiers[r.preNew.TierName].ModelKey].HFRevisionSHA)) {
			return fail("unverified bootstrap")
		}
		if r.initErr {
			return nil, errors.New("initialization failed")
		}
		if r.preNew.GPU == "A100" {
			return []byte("AR_READY:bfloat16\n"), nil
		}
		return []byte("AR_READY:fp8_per_tensor\n"), nil
	case "upload":
		if len(args) != 4 || args[3] != "/content/ar-input.json" {
			return fail("upload protocol")
		}
		b, err := os.ReadFile(args[2])
		if err != nil {
			return fail("no prompt")
		}
		rows, err := r.events()
		if err != nil || len(rows) == 0 {
			return fail("missing intent")
		}
		i := rows[len(rows)-1]
		if i.Phase != "intent" || i.PromptSHA256 != digest(b) || i.WorkerScriptSHA256 != ColabWorkerScriptSHA256 || i.SessionName != args[1] {
			return fail("upload preceded pinned intent")
		}
		r.payloads = append(r.payloads, b)
	case "download":
		if len(args) != 4 || args[2] != "/content/ar-output.json" || len(r.payloads) == 0 || len(r.batches) == 0 {
			return fail("unexpected download")
		}
		choices := make([]string, 16)
		if r.c.opts.Problem.Mode == admission.Moonshot {
			choices = make([]string, 32)
		}
		copy(choices, r.batches[0])
		r.batches = r.batches[1:]
		raw, err := novelty.Canonical(map[string]any{"candidates": choices, "prompt_sha256": digest(r.payloads[len(r.payloads)-1])})
		if err != nil {
			return nil, err
		}
		return nil, os.WriteFile(args[3], raw, 0600)
	default:
		return fail("unexpected CLI operation")
	}
	return nil, nil
}
func (r *colabRig) events() ([]ColabEgressRecord, error) {
	d, err := openStage(r.c.opts.RunRoot, false)
	if err != nil {
		return nil, err
	}
	defer d.Close()
	return readColabRecords(d, r.c.opts.Problem.RunID)
}
func (r *colabRig) state(t *testing.T) ColabCUState {
	t.Helper()
	d, err := openStage(r.c.opts.RunRoot, false)
	must(t, err)
	defer d.Close()
	s, err := loadCUState(d)
	must(t, err)
	return s
}

func TestColabSelectTierStrictD3a(t *testing.T) {
	for _, tc := range []struct {
		mode                  string
		live, effective, high int64
		reason                string
		ok                    bool
	}{
		{admission.Standard, 1375000, 1375000, 26000, "", true},
		{admission.Standard, 1375001, 1375001, 20000, "tier_32b_unverified_preflight", true},
		{admission.Standard, 1375001, 1375001, 20001, "", false},
		{admission.Standard, 54001, 54000, 0, "", false},
		{admission.Standard, 54001, 54001, 26001, "", false},
		{admission.Moonshot, 60000, 60000, 0, "", false},
		{admission.Moonshot, 60001, 60001, 70000, "tier_32b_unverified_preflight", true},
		{admission.Moonshot, 120000, 120000, 70001, "", false},
	} {
		got, err := SelectTier(tc.mode, tc.live, tc.effective, tc.high)
		if tc.ok != (err == nil) || tc.ok && (got.TierName != "tier_8b" || got.GPUCascadeReason != tc.reason) {
			t.Fatal(tc, got, err)
		}
	}
	m, err := LoadColabRuntimeMatrix()
	must(t, err)
	tier := m.Tiers["tier_32b"]
	tier.PreflightStatus = "verified_live"
	m.Tiers["tier_32b"] = tier
	if v, err := selectColabTier(m, admission.Moonshot, 80000, 80000, 0, false); err != nil || v.TierName != "tier_32b" {
		t.Fatal(v, err)
	}
	if _, err := selectColabTier(m, admission.Moonshot, 80000, 56000, 0, true); !errors.Is(err, ErrColabBudget) {
		t.Fatal("503 downgraded on budget failure")
	}
}

func TestColabCLIClosedParsingAndPins(t *testing.T) {
	tr := pinnedMatrix.Transport
	usage := "Current balance: 99.1239 compute units\nUsage rate: 2.7301/hr\nActive assignments: 1\n"
	u, err := parseColabUsage([]byte(tr.BannerPrefixes[0]+"\n"+usage), tr)
	must(t, err)
	if u != (ColabUsage{99123, 2731, 1}) {
		t.Fatal(u)
	}
	for _, bad := range []string{"", usage + usage, strings.Replace(usage, "2.7301", "NaN", 1), usage + "oops", strings.Replace(usage, "99.1239", "99999999999999999", 1)} {
		if _, err := parseColabUsage([]byte(bad), tr); err == nil {
			t.Fatal("ambiguous usage")
		}
	}
	name := "ar-leaf-aaaaaaaa-bbbbbbbb"
	line := "[other] ep | Hardware: L4 | Shape: STANDARD | Variant: GPU"
	if !sessionAbsent([]byte(line), tr, name) {
		t.Fatal("absent session")
	}
	for _, bad := range []string{"", strings.Replace(line, "other", name, 1), strings.Replace(line, "other", "?", 1), "invalid", line + "\nunknown"} {
		if sessionAbsent([]byte(bad), tr, name) {
			t.Fatal("unconfirmed session")
		}
	}
	path := filepath.Join(t.TempDir(), "colab")
	must(t, os.WriteFile(path, []byte("#!/bin/sh\nprintf '%s' \"$COLAB_CLI_ASSIGN_RETRIES\"\n"), 0700))
	c := &ColabCUController{matrix: pinnedMatrix, opts: ColabOptions{ColabBinary: path}}
	raw, err := c.command(t.Context(), "usage")
	must(t, err)
	if string(raw) != "1" {
		t.Fatal("assignment retries")
	}
	must(t, os.Chmod(path, 0775))
	if _, err := c.command(t.Context(), "usage"); err == nil {
		t.Fatal("writable CLI")
	}
	must(t, os.Symlink(path, path+"-link"))
	c.opts.ColabBinary = path + "-link"
	if _, err := c.command(t.Context(), "usage"); err == nil {
		t.Fatal("symlink CLI")
	}
	c.opts.ColabBinary = "colab"
	if _, err := c.command(t.Context(), "usage"); err == nil {
		t.Fatal("PATH CLI")
	}
}

func TestColabCLIResolvesMissingHome(t *testing.T) {
	t.Setenv("HOME", "")
	home, err := ownerHomeDir(strconv.Itoa(os.Geteuid()))
	must(t, err)
	path := filepath.Join(t.TempDir(), "colab")
	must(t, os.WriteFile(path, []byte("#!/bin/sh\nprintf '%s' \"$HOME\"\n"), 0700))
	c := &ColabCUController{matrix: pinnedMatrix, opts: ColabOptions{ColabBinary: path}}
	raw, err := c.command(t.Context(), "usage")
	must(t, err)
	if string(raw) != home {
		t.Fatal("CLI did not inherit the account home")
	}
}

func TestColabAssignment503ObservedCLIError(t *testing.T) {
	matrix, err := LoadColabRuntimeMatrix()
	must(t, err)
	observed := "ColabRequestError: Failed to issue request POST https://colab.research.google.com/tun/m/assign: Service Unavailable"
	wrapped := "ColabRequestError: Failed to issue request POST \nhttps://colab.research.google.com/tun/m/assign?nbh=00000000_0000_0000_0000_00000\n0000000........&variant=GPU&accelerator=L4: Service Unavailable"
	for _, tc := range []struct {
		name string
		raw  string
		want error
	}{
		{"observed-cli-503", observed, errCapacity503},
		{"observed-cli-503-wrapped", wrapped, errCapacity503},
		{"http-503", "HTTP 503", errCapacity503},
		{"forbidden", "403 Forbidden", errColabCLI},
		{"colab-unauthorized", "ColabRequestError: Failed to issue request POST https://colab.research.google.com/tun/m/assign: Unauthorized", errColabCLI},
		{"colab-unauthorized-then-blank-unavailable", "ColabRequestError: Failed to issue request POST https://colab.research.google.com/tun/m/assign: Unauthorized\n\nNote: Service Unavailable", errColabCLI},
		{"generic-unavailable", "Service Unavailable", errColabCLI},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := &ColabCUController{matrix: matrix, invoke: func(context.Context, string, ...string) ([]byte, error) {
				return []byte(tc.raw), errors.New("CLI failed")
			}}
			_, err := c.command(t.Context(), "new", "-s", "ar-leaf-aaaaaaaa-bbbbbbbb", "--gpu", "H100")
			if !errors.Is(err, tc.want) {
				t.Fatal(tc.name, err)
			}
		})
	}
}

func TestColabRoutingAllocationAndGuard(t *testing.T) {
	for _, tc := range []struct {
		name    string
		fail    []string
		want    []string
		success bool
	}{
		{"preferred", nil, []string{"H100"}, true},
		{"second", []string{"HTTP 503"}, []string{"H100", "A100"}, true},
		{"capacity", []string{"HTTP 503", "503 Server Error"}, []string{"H100", "A100", "L4"}, true},
		{"non-capacity", []string{"HTTP 403"}, []string{"H100"}, false},
		{"not-all-503", []string{"HTTP 503", "timeout 503 seconds"}, []string{"H100", "A100"}, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := newColabRig(t, "", "run-route")
			r.c.opts.Problem.Mode = admission.Moonshot
			tier := r.c.matrix.Tiers["tier_32b"]
			tier.PreflightStatus = "verified_live"
			r.c.matrix.Tiers["tier_32b"] = tier
			r.newFailure = tc.fail
			err := r.c.Start(t.Context(), "call0001")
			if (err == nil) != tc.success || !slices.Equal(r.gpus, tc.want) {
				t.Fatal(tc, r.gpus, err)
			}
			if err == nil {
				if len(tc.want) == 3 && r.c.active.identity.GPUCascadeReason != "tier_32b_capacity_503" {
					t.Fatal("missing reason")
				}
				r.advance(time.Second)
				must(t, r.c.Close())
			}
		})
	}
	for _, mode := range []string{"fast_pass", "denied", "assigned"} {
		t.Run(mode, func(t *testing.T) {
			r := newColabRig(t, "", "run-guard")
			want := ErrColabDisabled
			switch mode {
			case "fast_pass":
				r.c.opts.Stage4Mode = mode
			case "denied":
				r.c.opts.AllowColabProver = false
				want = ErrColabDisallowed
			case "assigned":
				r.assignments = 1
				want = ErrColabBusy
			}
			if err := r.c.Start(t.Context(), "call0001"); !errors.Is(err, want) {
				t.Fatal(err)
			}
			must(t, r.c.Close())
			if mode != "assigned" && len(r.calls) != 0 || mode == "assigned" && !slices.Equal(r.calls, []string{"usage"}) {
				t.Fatal(r.calls)
			}
		})
	}
}

func TestColabAccountLagAcrossRunsABC(t *testing.T) {
	host := t.TempDir()
	a := newColabRig(t, host, "run-A")
	a.balance = 54150
	must(t, a.c.Start(t.Context(), "call0001"))
	if a.preNew.StartPriorLagMCU != 0 {
		t.Fatal("nonzero initial lag")
	}
	for _, path := range []string{filepath.Join(host, colabLock), filepath.Join(host, lagFile), filepath.Join(host, leaseDir, a.preNew.SessionName+".json"), filepath.Join(a.c.opts.RunRoot, proofDir, cuStateFile)} {
		info, err := os.Stat(path)
		must(t, err)
		if info.Mode() != 0600 {
			t.Fatal("nonprivate accounting file")
		}
	}
	b := newColabRig(t, host, "run-B")
	if err := b.c.Start(t.Context(), "call0002"); !errors.Is(err, ErrColabBusy) || len(b.calls) != 0 {
		t.Fatal("host flock", err)
	}
	a.advance(120 * time.Second)
	must(t, a.c.Close()) // 100 mCU, still unpaid
	b.now = a.now
	b.balance = 54100
	if err := b.c.Start(t.Context(), "call0002"); !errors.Is(err, ErrColabBudget) {
		t.Fatal("A -> B reserve", err)
	}
	b.balance = 54150
	must(t, b.c.Start(t.Context(), "call0002"))
	if b.preNew.StartPriorLagMCU != 100 || b.state(t).InflightSession.StartPriorLagMCU != 100 {
		t.Fatal("lost prior lag")
	}
	b.advance(120 * time.Second)
	b.balance -= 100 // A bills; B still owes its own 100
	must(t, b.c.Close())
	var lag []AccountLagEntry
	must(t, novelty.Decode(readTest(t, filepath.Join(host, lagFile)), &lag))
	if len(lag) != 2 || lag[1].RunID != "run-B" || lag[1].SettledUnbilledMCU != 100 {
		t.Fatal(lag)
	}
	c := newColabRig(t, host, "run-C")
	c.now = a.now.Add(300 * time.Second)
	c.balance = b.balance
	if err := c.c.Start(t.Context(), "call0003"); !errors.Is(err, ErrColabBudget) || len(c.gpus) != 0 {
		t.Fatal("C ignored B after A expiry", err)
	}
	must(t, novelty.Decode(readTest(t, filepath.Join(host, lagFile)), &lag))
	if len(lag) != 1 || lag[0].RunID != "run-B" {
		t.Fatal(lag)
	}
	c.now = b.now.Add(300 * time.Second)
	must(t, c.c.Start(t.Context(), "call0003"))
	if c.preNew.StartPriorLagMCU != 0 {
		t.Fatal("expired lag")
	}
	c.advance(time.Second)
	must(t, c.c.Close())
}

func TestColabActiveSessionWatchdog(t *testing.T) {
	r := newColabRig(t, "", "run-active")
	must(t, r.c.Start(t.Context(), "call0001"))
	first := r.c.active
	i := first.identity
	i.Phase, i.TimestampUTC, i.CallID = "intent", utcStamp(r.now), "call0001"
	i.BranchID, i.NodeID, i.NodeRevision, i.LeafDecl, i.GoalSHA256 = "b01", "leaf", 1, "answer", digest([]byte("True"))
	i.SanitizedOK, i.PromptSHA256, i.WorkerScriptSHA256 = true, digest([]byte("{}")), ColabWorkerScriptSHA256
	must(t, appendColabEgress(first.stage, i))
	must(t, commitColabEvent(first.stage, r.c.opts.Authority, vectorComplete(i, "")))
	r.advance(180 * time.Second)
	r.balance -= 26000
	must(t, r.c.Close())
	must(t, r.c.Start(t.Context(), "call0002"))
	s := r.c.active
	if s.state.CompletedSessionsMCU != 26000 {
		t.Fatal("prior debit not carried forward")
	}
	r.advance(180 * time.Second)
	r.balance -= 3700
	if err := s.tick(); !errors.Is(err, ErrColabBudget) {
		t.Fatal("26000 + 3700 + 400 >= 30000", err)
	}
	if state := r.state(t); state.HighWaterTotalMCU != 29700 || state.InflightSession.HighWaterSessionMCU != 3700 {
		t.Fatal(state)
	}
	must(t, r.c.Close())
	m := r.c.matrix
	tier := m.Tiers["tier_8b"]
	for _, v := range []struct{ rate, delay, want int64 }{{3000, 180, 400}, {12000, 180, 1000}, {12000, 225, 1150}, {12000, 120, 1000}} {
		if got := dynamicMarginMCU(m, tier, v.rate, v.delay); got != v.want {
			t.Fatal(v, got)
		}
	}
	m.CUPolicy.PollIntervalSec = 240
	m.Transport.SubcommandTimeoutsSec.Usage = 45
	if got := dynamicMarginMCU(m, tier, 12000, 240); got != 1250 {
		t.Fatal("matrix timings not used", got)
	}
}

func TestColabFailedPollMonotonicAndObservedRate(t *testing.T) {
	r := newColabRig(t, "", "run-polls")
	must(t, r.c.Start(t.Context(), "call0001"))
	s := r.c.active
	r.advance(180 * time.Second)
	r.usageErr = true
	must(t, s.tick())
	if state := r.state(t); state.HighWaterTotalMCU != 150 || state.InflightSession.LastOKPollUTC != r.preNew.StartedUTC {
		t.Fatal(state)
	}
	r.advance(180 * time.Second)
	r.usageErr = false
	r.rate = 6000
	must(t, s.tick())
	r.advance(180 * time.Second)
	r.usageErr = true
	must(t, s.tick())
	if state := r.state(t); state.HighWaterTotalMCU != 900 || state.InflightSession.MaxObservedRateMCU != 6000 {
		t.Fatal(state)
	}
	r.advance(180 * time.Second)
	if err := s.tick(); !errors.Is(err, ErrColabBudget) {
		t.Fatal("two failed polls", err)
	}
	if state := r.state(t); state.HighWaterTotalMCU != 1500 {
		t.Fatal(state)
	}
	must(t, r.c.Close())
	if state := r.state(t); state.InflightSession != nil || state.CompletedSessionsMCU != 1500 {
		t.Fatal(state)
	}
	rows, err := r.events()
	must(t, err)
	if len(rows) != 1 || rows[0].ConservativeRateMCUPerHr != 3000 || rows[0].SessionCUMilli != 1500 {
		t.Fatal(rows)
	}
}

func TestColabRejectsActiveRollbackAndProtectsReserve(t *testing.T) {
	for _, rollback := range []bool{true, false} {
		r := newColabRig(t, "", "run-rollback")
		must(t, r.c.Start(t.Context(), "call0001"))
		s := r.c.active
		before := r.state(t)
		r.advance(180 * time.Second)
		must(t, s.tick())
		want := ErrColabBudget
		if rollback {
			must(t, savePrivate(s.stage, cuStateFile, before))
			want = errColabState
		} else {
			r.balance = 50400
		}
		r.advance(180 * time.Second)
		if err := s.tick(); !errors.Is(err, want) {
			t.Fatal(err)
		}
		must(t, r.c.Close())
	}
}

func TestColabWatchdogControlsProvisioning(t *testing.T) {
	r := newColabRig(t, "", "run-init")
	r.c.matrix.CUPolicy.PollIntervalSec = 1
	r.c.invoke = func(ctx context.Context, op string, args ...string) ([]byte, error) {
		if op == "exec" {
			r.mu.Lock()
			r.usageErr = true
			r.mu.Unlock()
			<-ctx.Done()
			return nil, ctx.Err()
		}
		return r.invoke(ctx, op, args...)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 8*time.Second)
	defer cancel()
	if err := r.c.Start(ctx, "call0001"); err == nil || ctx.Err() != nil {
		t.Fatal("watchdog did not cancel initialization", err)
	}
	if !slices.Contains(r.calls, "stop") {
		t.Fatal(r.calls)
	}
	rows, err := r.events()
	must(t, err)
	if len(rows) != 1 || rows[0].EffectiveDtype != "uninitialized" || rows[0].SessionCUMilli <= 0 {
		t.Fatal(rows)
	}
}

func TestColabUninitializedZeroElapsedSettlement(t *testing.T) {
	r := newColabRig(t, "", "run-zero-elapsed")
	r.initErr = true
	if err := r.c.Start(t.Context(), "call0001"); !errors.Is(err, errColabCLI) {
		t.Fatal(err)
	}
	rows, err := r.events()
	must(t, err)
	if len(rows) != 1 || rows[0].Phase != "session_settled" || rows[0].EffectiveDtype != "uninitialized" ||
		rows[0].ElapsedSec != 0 || rows[0].SessionCUMilli != 1 || rows[0].Validate() != nil || r.state(t).CompletedSessionsMCU != 1 {
		t.Fatal(rows)
	}
}

func TestColabStopIndependentOfCancellationAndSessionFailure(t *testing.T) {
	r := newColabRig(t, "", "run-cancel")
	r.stopErr = true
	ctx, cancel := context.WithCancel(t.Context())
	must(t, r.c.Start(ctx, "call0001"))
	r.advance(time.Second)
	cancel()
	if err := r.c.Close(); err != nil && !errors.Is(err, context.Canceled) {
		t.Fatal(err)
	}
	if !slices.Equal(r.calls[len(r.calls)-3:], []string{"stop", "sessions", "usage"}) || r.state(t).InflightSession != nil {
		t.Fatal("canceled teardown", r.calls)
	}
	for _, unknown := range []bool{true, false} {
		r := newColabRig(t, "", "run-unconfirmed")
		must(t, r.c.Start(t.Context(), "call0001"))
		r.advance(time.Second)
		r.sessionsErr = unknown
		r.sessions = "[" + r.preNew.SessionName + "] ep | Hardware: L4 | Shape: STANDARD | Variant: GPU"
		if err := r.c.Close(); !errors.Is(err, ErrOrphanSessionUnconfirmed) || r.state(t).InflightSession == nil {
			t.Fatal(err)
		}
		r.sessionsErr = false
		r.sessions = "[colab] No active sessions found on server."
		r.c.opts.AllowColabProver = false
		r.c.opts.Stage4Mode = "fast_pass"
		must(t, r.c.ReconcileOrphans(ctx))
		if r.state(t).InflightSession != nil {
			t.Fatal("denied recovery skipped orphan")
		}
	}
}

// Leave the durable creating lease as if the process died immediately after
// new, before the first watchdog poll (and before any inference intent).
func (r *colabRig) crashAfterNew(t *testing.T) colabLease {
	t.Helper()
	a, err := r.c.acquire(true)
	must(t, err)
	s, err := r.c.reserve(t.Context(), a, "cli_flag", "crash001", 0)
	must(t, err)
	_, err = r.c.command(t.Context(), "new", "-s", s.lease.SessionName, "--gpu", s.lease.Reservation.GPU)
	must(t, err)
	if live, err := s.lease.live(); err != nil || !live {
		t.Fatal(live, err)
	}
	s.lease.PIDStartTicks++
	if live, err := s.lease.live(); err != nil || live {
		t.Fatal("PID reuse", live, err)
	}
	must(t, a.saveLease(s.lease))
	s.cancel(context.Canceled)
	must(t, s.stage.Close())
	must(t, a.close())
	return s.lease
}

func TestColabIdleRecoveryMissingStateDir(t *testing.T) {
	parent := t.TempDir()
	must(t, os.Chmod(parent, 0500))
	r := newColabRig(t, filepath.Join(parent, "state"), "run-idle")
	check := func(want error) {
		t.Helper()
		if err := r.c.ReconcileOrphans(t.Context()); !errors.Is(err, want) {
			t.Errorf("ReconcileOrphans: got %v, want %v", err, want)
		}
		if err := r.c.Close(); !errors.Is(err, want) {
			t.Errorf("idle Close: got %v, want %v", err, want)
		}
		if len(r.calls) != 0 {
			t.Fatalf("unexpected Colab calls: %v", r.calls)
		}
	}
	check(nil)
	entries, err := os.ReadDir(parent)
	must(t, err)
	if len(entries) != 0 {
		t.Fatalf("idle recovery wrote to the read-only parent: %v", entries)
	}

	must(t, os.Chmod(parent, 0700))
	must(t, os.Symlink(t.TempDir(), r.c.stateDir))
	check(ErrUnsafePath)

	// Even before the first lease exists, respect a concurrent provisioner.
	r.c.stateDir = filepath.Join(parent, "account")
	a, err := r.c.acquire(true)
	must(t, err)
	defer a.close()
	check(ErrColabBusy)
}

func TestColabFirstPollCrashTeardownOnlyOnce(t *testing.T) {
	r := newColabRig(t, "", "run-crash")
	l := r.crashAfterNew(t)
	r.advance(61*time.Second + time.Nanosecond)
	r.stopErr = true
	r.balance -= 10
	r.c.opts.AllowColabProver = false
	r.c.opts.Stage4Mode = "fast_pass"
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	must(t, r.c.ReconcileOrphans(ctx))
	n := len(r.calls)
	must(t, r.c.ReconcileOrphans(ctx))
	if len(r.calls) != n {
		t.Fatal("repeated teardown")
	}
	rows, err := r.events()
	must(t, err)
	if len(rows) != 1 || rows[0].Phase != "session_settled" || rows[0].EffectiveDtype != "uninitialized" || rows[0].SessionName != l.SessionName || rows[0].ElapsedSec != 62 || rows[0].StartBalanceMCU != 120000 || rows[0].StopBalanceMCU != 119990 || rows[0].SessionCUMilli != 52 {
		t.Fatal(rows)
	}
	must(t, ReconcileEgressRecords(r.c.opts.RunRoot, r.c.opts.Authority, l.RunID))
	models, err := ColabAttributions(r.c.opts.RunRoot, r.c.opts.Authority, l.RunID)
	must(t, err)
	if len(models) != 1 || models[0].Calls != 0 || models[0].CumulativeCUMilli != 52 || models[0].EffectiveDtype != "uninitialized" {
		t.Fatal(models)
	}
	state := r.state(t)
	if state.CompletedSessionsMCU != 52 || state.HighWaterTotalMCU != 52 || state.InflightSession != nil {
		t.Fatal(state)
	}
}

func TestColabSettlementCrashJournal(t *testing.T) {
	for _, boundary := range []string{"observed", "account", "run", "egress", "ledger"} {
		t.Run(boundary, func(t *testing.T) {
			r := newColabRig(t, "", "run-journal")
			l := r.crashAfterNew(t)
			r.advance(120 * time.Second)
			a, err := r.c.acquire(true)
			must(t, err)
			d, err := openStage(r.c.opts.RunRoot, false)
			must(t, err)
			state := r.state(t)
			must(t, r.c.stop(l.SessionName))
			must(t, r.c.freezeSettlement(a, d, state, &l))
			if boundary != "observed" {
				lag := AccountLagEntry{l.SessionName, l.RunID, 100, l.Settlement.SessionStoppedUTC, utcStamp(r.now.Add(lagRetention))}
				_, err := a.lag(r.now, &lag)
				must(t, err)
			}
			if oneOf(boundary, "run", "egress", "ledger") {
				must(t, saveCUState(d, ColabCUState{colabStateSchema, 100, 100, nil}))
			}
			if boundary == "egress" {
				must(t, appendColabEgress(d, *l.Settlement))
			}
			if boundary == "ledger" {
				must(t, commitColabEvent(d, r.c.opts.Authority, *l.Settlement))
			}
			must(t, a.close())
			must(t, d.Close())
			r.advance(30 * time.Second)
			r.balance -= 80
			must(t, r.c.ReconcileOrphans(t.Context()))
			must(t, r.c.ReconcileOrphans(t.Context()))
			rows, err := r.events()
			must(t, err)
			if len(rows) != 1 || rows[0].EventDigest() != l.Settlement.EventDigest() || r.state(t).CompletedSessionsMCU != 100 {
				t.Fatal("reposted charge", rows)
			}
			var lag []AccountLagEntry
			must(t, novelty.Decode(readTest(t, filepath.Join(r.c.stateDir, lagFile)), &lag))
			if len(lag) != 1 || lag[0].SettledUnbilledMCU != 100 {
				t.Fatal(lag)
			}
			_, err = ColabAttributions(r.c.opts.RunRoot, r.c.opts.Authority, l.RunID)
			must(t, err)
		})
	}
}

func TestColabAccountingCorruptionStopsBeforeAllocation(t *testing.T) {
	for _, bad := range []struct{ file, content string }{{lagFile, "null"}, {lagFile, "[{}]"}, {cuStateFile, "{}"}, {cuStateFile, `{"schema_version":"ar.colab_cu_state.v1","completed_sessions_mcu":10,"high_water_total_mcu":9}`}} {
		r := newColabRig(t, "", "run-corrupt")
		dir := r.c.stateDir
		if bad.file == cuStateFile {
			dir = filepath.Join(r.c.opts.RunRoot, proofDir)
		}
		writeTest(t, filepath.Join(dir, bad.file), []byte(bad.content))
		if err := r.c.Start(t.Context(), "call0001"); err == nil || len(r.gpus) > 0 {
			t.Fatal("corrupt accounting bypass", bad.file, err)
		}
	}
}
