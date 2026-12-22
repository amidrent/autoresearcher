package proof

import (
	"context"
	"errors"
	"fmt"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
)

const (
	colabStateSchema = "ar.colab_cu_state.v1"
	cuStateFile      = ".colab_cu_state.json"
	lagFile          = "colab_account_lag.json"
	leaseDir         = "colab-leases"
	colabLock        = "colab.lock"
	lagRetention     = 300 * time.Second
	maxColabMCU      = 1 << 52
	maxColabRate     = 1_000_000_000
)

var (
	ErrColabDisabled            = errors.New("Colab disabled outside blueprint portfolio")
	ErrColabDisallowed          = errors.New("Colab not authorized")
	ErrColabBudget              = errors.New("Colab CU guard stopped paid work")
	ErrColabBusy                = errors.New("Colab assignment or controller already active")
	ErrOrphanSessionUnconfirmed = errors.New("Colab session stop unconfirmed")
	errColabState               = errors.New("invalid or regressed Colab accounting")
	errBatchClosed              = errors.New("Colab batch complete")
)

type ColabCUState struct {
	SchemaVersion        string           `json:"schema_version"`
	CompletedSessionsMCU int64            `json:"completed_sessions_mcu"`
	HighWaterTotalMCU    int64            `json:"high_water_total_mcu"`
	InflightSession      *InflightSession `json:"inflight_session,omitzero"`
}

type InflightSession struct {
	SessionName              string `json:"session_name"`
	TierName                 string `json:"tier_name"`
	GPU                      string `json:"gpu"`
	ReservedMCU              int64  `json:"reserved_mcu"`
	StartBalanceMCU          int64  `json:"start_balance_mcu"`
	StartPriorLagMCU         int64  `json:"start_prior_lag_mcu"`
	StartedUTC               string `json:"started_utc"`
	LastOKPollUTC            string `json:"last_ok_poll_utc"`
	ConservativeRateMCUPerHr int64  `json:"conservative_rate_mcu_per_hr"`
	MaxObservedRateMCU       int64  `json:"max_observed_rate_mcu_per_hr"`
	HighWaterSessionMCU      int64  `json:"high_water_session_mcu"`
}

type AccountLagEntry struct {
	SessionName        string `json:"session_name"`
	RunID              string `json:"run_id"`
	SettledUnbilledMCU int64  `json:"settled_unbilled_mcu"`
	SettledUTC         string `json:"settled_utc"`
	ExpiresUTC         string `json:"expires_utc"`
}

func colabTime(stamp string) time.Time { t, _ := time.Parse(time.RFC3339Nano, stamp); return t }

func (s ColabCUState) Validate() error {
	if s.SchemaVersion != colabStateSchema || s.CompletedSessionsMCU < 0 || s.HighWaterTotalMCU < s.CompletedSessionsMCU || s.HighWaterTotalMCU > maxColabMCU {
		return errColabState
	}
	if f := s.InflightSession; f != nil {
		t := pinnedMatrix.Tiers[f.TierName]
		if !sessionPattern.MatchString(f.SessionName) || !slices.Contains(t.GPUCascadeOrder, f.GPU) ||
			f.ReservedMCU != t.ReserveMarginMCU || f.ConservativeRateMCUPerHr != t.ConservativeCUPerHrMCU ||
			!validTime(f.StartedUTC) || !validTime(f.LastOKPollUTC) || colabTime(f.LastOKPollUTC).Before(colabTime(f.StartedUTC)) ||
			min(f.StartPriorLagMCU, f.StartBalanceMCU, f.HighWaterSessionMCU, f.MaxObservedRateMCU) < 0 ||
			max(f.StartPriorLagMCU, f.StartBalanceMCU, f.HighWaterSessionMCU) > maxColabMCU || f.MaxObservedRateMCU > maxColabRate ||
			s.HighWaterTotalMCU < s.CompletedSessionsMCU+f.HighWaterSessionMCU {
			return errColabState
		}
	}
	return nil
}

func (f *InflightSession) rate() int64             { return max(f.ConservativeRateMCUPerHr, f.MaxObservedRateMCU) }
func (f *InflightSession) billed(drop int64) int64 { return max(0, drop-f.StartPriorLagMCU) }
func ceilDiv(n, d int64) int64                     { return n/d + min(1, n%d) }

// Compute ceil(delta * rate / hour) without floating point, first splitting
// hours to keep even an entire outage inside the fixed-point domain.
func elapsedMCU(delta time.Duration, rate int64) int64 {
	hours, rest := delta/time.Hour, delta%time.Hour
	seconds := int64(rest / time.Second)
	fraction := int64(rest % time.Second)
	return int64(hours)*rate + ceilDiv(seconds*rate+ceilDiv(fraction*rate, 1e9), 3600)
}

func (s *ColabCUState) poll(now time.Time, u ColabUsage, ok bool) (int64, error) {
	f := s.InflightSession
	if f == nil || s.Validate() != nil {
		return 0, errColabState
	}
	last, start := colabTime(f.LastOKPollUTC), colabTime(f.StartedUTC)
	if now.Before(last) || now.Sub(start) == math.MaxInt64 {
		return 0, errColabState
	}
	var billed int64
	if ok {
		if u.BalanceMCU < 0 || u.BalanceMCU > maxColabMCU || u.UsageRateMCU < 0 || u.UsageRateMCU > maxColabRate {
			return 0, errColabState
		}
		f.MaxObservedRateMCU = max(f.MaxObservedRateMCU, u.UsageRateMCU)
		drop := max(0, f.StartBalanceMCU-u.BalanceMCU)
		billed = f.billed(drop)
		f.HighWaterSessionMCU = max(drop, elapsedMCU(now.Sub(start), f.rate()), f.HighWaterSessionMCU)
		f.LastOKPollUTC = utcStamp(now)
	} else {
		// Do not move LastOKPollUTC on error. Each outage increment is
		// deliberately conservative, including consecutive failures.
		f.HighWaterSessionMCU += elapsedMCU(now.Sub(last), f.rate())
	}
	s.HighWaterTotalMCU = max(s.HighWaterTotalMCU, s.CompletedSessionsMCU+f.HighWaterSessionMCU)
	return max(0, f.HighWaterSessionMCU-billed), s.Validate()
}

func dynamicMarginMCU(m ColabRuntimeMatrix, t ColabTier, rate, actualSinceLastTickSec int64) int64 {
	interval := m.CUPolicy.PollIntervalSec
	delay := max(0, actualSinceLastTickSec-interval)
	timeouts := m.Transport.SubcommandTimeoutsSec
	horizon := interval + delay + timeouts.Usage + timeouts.Stop + timeouts.Sessions
	if rate <= 0 || horizon < 0 || horizon > math.MaxInt64/rate {
		return maxColabMCU
	}
	return max(t.NextPollMarginMCU+t.TeardownMarginMCU, ceilDiv(horizon*rate, 3600))
}

func runCap(policy ColabCUPolicy, mode string) int64 {
	switch mode {
	case admission.Standard:
		return policy.StandardRunCapMCU
	case admission.Moonshot:
		return policy.MoonshotRunCapMCU
	}
	return 0
}

type ColabTierSelection struct{ TierName, GPUCascadeReason string }

// Capacity and affordability are separate decisions. Always price the
// original target *before* considering an unverified tier or an HTTP 503.
func SelectTier(mode string, liveBalanceMCU, effectiveBalanceMCU, highWaterTotalMCU int64) (ColabTierSelection, error) {
	plan, err := colabCascadePlan(pinnedMatrix, mode, liveBalanceMCU, effectiveBalanceMCU, highWaterTotalMCU, nil)
	if err != nil {
		return ColabTierSelection{}, err
	}
	return ColabTierSelection{plan[0].TierName, plan[0].GPUCascadeReason}, nil
}

type colabCascadeTarget struct{ TierName, GPU, GPUCascadeReason string }

func colabCascadePlan(m ColabRuntimeMatrix, mode string, live, effective, high int64, refused map[string]bool) ([]colabCascadeTarget, error) {
	p := m.CUPolicy
	cap := runCap(p, mode)
	if cap == 0 || high < 0 || live < effective || live > maxColabMCU || m.Validate() != nil {
		return nil, errColabState
	}
	affordable := func(name string) bool {
		reserve := m.Tiers[name].ReserveMarginMCU
		return high <= cap-reserve && effective > p.AccountReserveFloorMCU+reserve
	}
	primary := "tier_32b"
	if mode == admission.Standard && live <= p.DownscaleThresholdMCU {
		primary = "tier_8b"
	}
	if !affordable(primary) {
		return nil, ErrColabBudget
	}
	var plan []colabCascadeTarget
	reason := ""
	if primary == "tier_32b" {
		reason = "tier_32b_unverified_preflight"
		if m.Tiers[primary].PreflightStatus == "verified_live" {
			plan = append(plan, colabCascadeTarget{primary, "H100", ""}, colabCascadeTarget{primary, "A100", ""})
			reason = "tier_32b_capacity_503"
		}
	}
	if m.Tiers["tier_8b"].PreflightStatus == "verified_live" && affordable("tier_8b") {
		plan = append(plan, colabCascadeTarget{"tier_8b", "L4", reason})
		if refused["L4"] && m.Tiers["tier_t4"].PreflightStatus == "verified_live" && affordable("tier_t4") {
			plan = append(plan, colabCascadeTarget{"tier_t4", "T4", "tier_8b_capacity_503"})
		}
	}
	if len(plan) == 0 {
		return nil, ErrColabBudget
	}
	return plan, nil
}

// The host lease doubles as a settlement write-ahead journal. The exact
// stop observation is durable before touching either account or run totals.
type colabLease struct {
	State               string                   `json:"state"`
	PID                 int                      `json:"pid"`
	PIDStartTicks       uint64                   `json:"pid_start_ticks"`
	RunID               string                   `json:"run_id"`
	SessionName         string                   `json:"session_name"`
	Epoch               int                      `json:"epoch"`
	AuthorizationSource string                   `json:"authorization_source"`
	GPUCascadeReason    string                   `json:"gpu_cascade_reason"`
	EffectiveDtype      string                   `json:"effective_dtype"`
	CompletedBeforeMCU  int64                    `json:"completed_before_mcu"`
	Reservation         InflightSession          `json:"reservation"`
	Settlement          *ColabEgressRecord       `json:"settlement,omitzero"`
	Refusal             *ColabRefusalObservation `json:"refusal,omitzero"`
}

func (l colabLease) path() string { return leaseDir + "/" + l.SessionName + ".json" }

func (l colabLease) identity() ColabEgressRecord {
	model := pinnedMatrix.Models[pinnedMatrix.Tiers[l.Reservation.TierName].ModelKey]
	return ColabEgressRecord{
		SchemaVersion: ColabEgressSchema, RunID: l.RunID, Epoch: l.Epoch, SessionName: l.SessionName,
		AllowColabProver: true, AuthorizationSource: l.AuthorizationSource,
		ModelRepo: model.HFRepo, ModelRevisionSHA: model.HFRevisionSHA, GPU: l.Reservation.GPU,
		EffectiveDtype: l.EffectiveDtype, GPUCascadeReason: l.GPUCascadeReason,
	}
}

func (l colabLease) Validate() error {
	r := l.identity()
	s := ColabCUState{colabStateSchema, l.CompletedBeforeMCU, l.CompletedBeforeMCU, &l.Reservation}
	if !nonempty(l.RunID) || !strings.HasPrefix(l.SessionName, "ar-leaf-"+digest([]byte(l.RunID))[:8]+"-") ||
		l.SessionName != l.Reservation.SessionName || l.PID < 1 || l.PIDStartTicks == 0 || l.Epoch < 1 ||
		!oneOf(l.AuthorizationSource, "intake_opt_in", "cli_flag") ||
		!validGPUCascadeReason(r.GPU, l.GPUCascadeReason) || colabRate(r.ModelRepo, r.ModelRevisionSHA, r.GPU, r.EffectiveDtype) == 0 ||
		l.Reservation.LastOKPollUTC != l.Reservation.StartedUTC || s.Validate() != nil {
		return errColabState
	}
	if o := l.Refusal; o != nil {
		if l.State != "capacity_refused" || l.Settlement != nil || l.EffectiveDtype != "uninitialized" || o.Validate() != nil ||
			o.RunID != l.RunID || o.Epoch != l.Epoch || o.SessionName != l.SessionName || o.AttemptedGPU != r.GPU || o.AttemptedTier != l.Reservation.TierName {
			return errColabState
		}
		return nil
	}
	if l.Settlement == nil {
		if !oneOf(l.State, "creating", "active", "stopping") {
			return errColabState
		}
		return nil
	}
	v := l.Settlement
	if l.State != "settling" || v.Validate() != nil || v.Phase != "session_settled" || v.RunID != l.RunID ||
		v.SessionName != l.SessionName || v.Epoch != l.Epoch || v.tuple() != r.tuple() ||
		v.GPUCascadeReason != r.GPUCascadeReason || v.AuthorizationSource != r.AuthorizationSource ||
		v.StartBalanceMCU != l.Reservation.StartBalanceMCU || v.SessionStartedUTC != l.Reservation.StartedUTC ||
		v.SessionCUMilli > maxColabMCU-l.CompletedBeforeMCU || v.StopBalanceMCU > maxColabMCU {
		return errColabState
	}
	return nil
}

func pidStartTicks(pid int) (uint64, error) {
	raw, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
	if err != nil {
		return 0, err
	}
	// comm is parenthesized and may itself contain spaces and ')'. Field
	// 22 is the twentieth field after the final right parenthesis.
	i := strings.LastIndexByte(string(raw), ')')
	fields := strings.Fields(string(raw[i+1:]))
	if i < 0 || len(fields) < 20 {
		return 0, errColabState
	}
	return strconv.ParseUint(fields[19], 10, 64)
}

func (l colabLease) live() (bool, error) {
	ticks, err := pidStartTicks(l.PID)
	if errors.Is(err, fs.ErrNotExist) {
		return false, nil
	}
	return ticks == l.PIDStartTicks, err
}

func savePrivate(d *PinnedDir, path string, value any) error {
	raw, err := novelty.Canonical(value)
	if err != nil {
		return err
	}
	return d.WriteAtomic(path, raw)
}

func loadPrivate(d *PinnedDir, path string, target any) error {
	f, _, err := openPrivate(d, path)
	if err != nil {
		return err
	}
	defer f.Close()
	info, err := f.Stat()
	if err != nil || info.Mode() != 0600 {
		return ErrUnsafePath
	}
	raw, err := d.readOpen(f, path, maxArtifact)
	if err != nil || novelty.Decode(raw, target) != nil {
		return errColabState
	}
	return nil
}

func loadCUState(d *PinnedDir) (ColabCUState, error) {
	var state ColabCUState
	err := loadPrivate(d, cuStateFile, &state)
	if errors.Is(err, fs.ErrNotExist) {
		return ColabCUState{SchemaVersion: colabStateSchema}, nil
	}
	if err != nil || state.Validate() != nil {
		return state, errColabState
	}
	return state, nil
}

func saveCUState(d *PinnedDir, state ColabCUState) error {
	if err := state.Validate(); err != nil {
		return err
	}
	prev, err := loadCUState(d)
	if err != nil || state.HighWaterTotalMCU < prev.HighWaterTotalMCU || state.CompletedSessionsMCU < prev.CompletedSessionsMCU {
		return errColabState
	}
	return savePrivate(d, cuStateFile, state)
}

type accountLock struct {
	dir  *PinnedDir
	file *os.File
}

func (a *accountLock) verify() error { return a.dir.checkFile(a.file, colabLock) }
func (a *accountLock) close() error  { return errors.Join(a.verify(), a.file.Close(), a.dir.Close()) }

func (a *accountLock) lag(now time.Time, add *AccountLagEntry) (int64, error) {
	if err := a.verify(); err != nil {
		return 0, err
	}
	var entries []AccountLagEntry
	err := loadPrivate(a.dir, lagFile, &entries)
	absent := errors.Is(err, fs.ErrNotExist)
	if !absent && (err != nil || entries == nil) {
		return 0, errColabState
	}
	live := []AccountLagEntry{}
	seen := map[string]AccountLagEntry{}
	var total int64
	for _, entry := range entries {
		settled, expires := colabTime(entry.SettledUTC), colabTime(entry.ExpiresUTC)
		if !validTime(entry.SettledUTC) || !validTime(entry.ExpiresUTC) || !expires.Equal(settled.Add(lagRetention)) ||
			settled.After(now) || !nonempty(entry.RunID) || !sessionPattern.MatchString(entry.SessionName) ||
			entry.SettledUnbilledMCU <= 0 || entry.SettledUnbilledMCU > maxColabMCU-total || seen[entry.SessionName].RunID != "" {
			return 0, errColabState
		}
		seen[entry.SessionName] = entry
		if expires.After(now) {
			live = append(live, entry)
			total += entry.SettledUnbilledMCU
		}
	}
	if add != nil && add.SettledUnbilledMCU > 0 && colabTime(add.ExpiresUTC).After(now) {
		if old, ok := seen[add.SessionName]; ok {
			if old != *add {
				return 0, errColabState
			}
		} else {
			if add.SettledUnbilledMCU > maxColabMCU-total {
				return 0, errColabState
			}
			live = append(live, *add)
			total += add.SettledUnbilledMCU
		}
	}
	if absent || !slices.Equal(entries, live) {
		if err := savePrivate(a.dir, lagFile, live); err != nil {
			return 0, err
		}
	}
	return total, a.verify()
}

func (a *accountLock) saveLease(l colabLease) error {
	if err := errors.Join(a.verify(), l.Validate()); err != nil {
		return err
	}
	return savePrivate(a.dir, l.path(), l)
}

func (a *accountLock) removeLease(l colabLease) error {
	if err := a.verify(); err != nil {
		return err
	}
	d, err := a.dir.subdir(leaseDir, false)
	if err != nil {
		return err
	}
	defer d.Close()
	name := l.SessionName + ".json"
	var current colabLease
	if loadPrivate(d, name, &current) != nil || canonicalDigest(current) != canonicalDigest(l) {
		return errColabState
	}
	if err = d.root.Remove(name); err != nil {
		return err
	}
	return errors.Join(d.dir.Sync(), d.Verify())
}

type ColabOptions struct {
	RunRoot, RepoRoot, ColabBinary, Stage4Mode string
	Problem                                    admission.Problem
	AllowColabProver                           bool
	Epoch                                      int
	Authority                                  Authority
}

// A controller is bound to one wave. Production derives the account lock
// from the real host account, not HOME, the run root or a worker parameter.
type ColabCUController struct {
	opts      ColabOptions
	matrix    ColabRuntimeMatrix
	stateDir  string
	now       func() time.Time
	invoke    func(context.Context, string, ...string) ([]byte, error)
	pinOnce   sync.Once
	binary    os.FileInfo
	mu        sync.Mutex
	active    *colabSession
	refusalMu sync.Mutex
	refusals  []ColabRefusalObservation
}

func NewColabCUController(o ColabOptions) (*ColabCUController, error) {
	if matrixError != nil || !nonempty(o.Problem.RunID) || o.RunRoot == "" {
		return nil, ErrInvalid
	}
	home, err := ownerHomeDir(strconv.Itoa(os.Geteuid()))
	if err != nil {
		return nil, err
	}
	if o.ColabBinary == "" {
		o.ColabBinary = filepath.Join(home, ".local/share/uv/tools/google-colab-cli/bin/colab")
	}
	return &ColabCUController{opts: o, matrix: pinnedMatrix, stateDir: filepath.Join(home, ".local/state/autoresearcher"), now: time.Now}, nil
}

func (c *ColabCUController) acquire(create bool) (*accountLock, error) {
	d, err := pinDir(c.stateDir, create, false)
	if !create && errors.Is(err, fs.ErrNotExist) {
		// No account directory means no leases. Otherwise lock even an
		// empty directory to serialize with the first reservation.
		return nil, nil
	}
	if errors.Is(err, syscall.ENOTDIR) || errors.Is(err, syscall.ELOOP) {
		// O_NOFOLLOW with O_DIRECTORY rejects symlinks as ENOTDIR on Linux.
		return nil, ErrUnsafePath
	}
	if err != nil {
		return nil, err
	}
	f, err := lockFile(d, colabLock, os.O_RDWR|os.O_CREATE, syscall.LOCK_EX|syscall.LOCK_NB)
	if err != nil {
		d.Close()
		if errors.Is(err, syscall.EWOULDBLOCK) {
			return nil, ErrColabBusy
		}
		return nil, err
	}
	info, err := f.Stat()
	if err != nil || info.Mode() != 0600 || d.dir.Sync() != nil {
		f.Close()
		d.Close()
		return nil, ErrUnsafePath
	}
	return &accountLock{d, f}, nil
}

// ReconcileOrphans deliberately has no admission, mode, or opt-in guard.
// Never use it to resume generation. Stop is bounded independently of ctx.
func (c *ColabCUController) ReconcileOrphans(_ context.Context) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.active != nil {
		select {
		case <-c.active.done:
			c.active = nil
		default:
			return ErrColabBusy
		}
	}
	return c.reconcileExisting()
}

func (c *ColabCUController) reconcileExisting() error {
	a, err := c.acquire(false)
	if err != nil || a == nil {
		return err
	}
	return errors.Join(c.reconcileLocked(a), a.close())
}

func (c *ColabCUController) reconcileLocked(a *accountLock) error {
	d, err := a.dir.subdir(leaseDir, false)
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	if err != nil {
		return err
	}
	defer d.Close()
	entries, err := d.dir.ReadDir(-1)
	if err != nil {
		return err
	}
	var result error
	for _, e := range entries {
		var l colabLease
		if !e.Type().IsRegular() || loadPrivate(d, e.Name(), &l) != nil || l.Validate() != nil || e.Name() != l.SessionName+".json" {
			result = errors.Join(result, errColabState)
			continue
		}
		alive, err := l.live()
		if err != nil || alive && oneOf(l.State, "creating", "active") {
			result = errors.Join(result, ErrColabBusy, err)
			continue
		}
		result = errors.Join(result, c.recoverLease(a, l))
	}
	return errors.Join(result, d.Verify())
}

func (c *ColabCUController) recoverLease(a *accountLock, l colabLease) error {
	if l.Settlement == nil && l.State != "capacity_refused" {
		if err := c.stop(l.SessionName); err != nil {
			return err
		}
	}
	// Do not use an arbitrary path in a stale lease as signing authority.
	// A different run can stop it but must wait for the owning run's recovery
	// (under its mutation lock) before the next reservation.
	if l.RunID != c.opts.Problem.RunID {
		return ErrRecoveryRequired
	}
	d, err := openStage(c.opts.RunRoot, false)
	if err != nil {
		return err
	}
	defer d.Close()
	state, err := loadCUState(d)
	if err != nil {
		return err
	}
	if l.Settlement == nil {
		if state.CompletedSessionsMCU != l.CompletedBeforeMCU {
			return errColabState
		}
		if l.State == "capacity_refused" {
			return c.discardRefusal(a, d, state, l)
		}
		if state.InflightSession == nil && l.State == "creating" {
			return a.removeLease(l)
		}
		if !l.matches(state.InflightSession) {
			return errColabState
		}
		if err := c.freezeSettlement(a, d, state, &l); err != nil {
			return err
		}
	}
	return c.postSettlement(a, d, l)
}

func (l colabLease) matches(f *InflightSession) bool {
	if f == nil {
		return false
	}
	copy := *f
	copy.LastOKPollUTC, copy.MaxObservedRateMCU, copy.HighWaterSessionMCU = l.Reservation.LastOKPollUTC, l.Reservation.MaxObservedRateMCU, 0
	return copy == l.Reservation && f.MaxObservedRateMCU >= l.Reservation.MaxObservedRateMCU
}

const refusalLog = "colab_refusals.jsonl"

type ColabRefusalObservation struct {
	SchemaVersion           string `json:"schema_version"`
	RunID                   string `json:"run_id"`
	ProblemID               string `json:"problem_id"`
	Epoch                   int    `json:"epoch"`
	Attempt                 int    `json:"attempt"`
	SessionName             string `json:"session_name"`
	AttemptedTier           string `json:"attempted_tier"`
	AttemptedGPU            string `json:"attempted_gpu"`
	NextCascadeReason       string `json:"next_cascade_reason"`
	ZeroAssignmentsPreStop  bool   `json:"zero_assignments_pre_stop"`
	ZeroAssignmentsPostStop bool   `json:"zero_assignments_post_stop"`
	BalanceUnchanged        bool   `json:"balance_unchanged"`
	TimestampUTC            string `json:"timestamp_utc"`
}

func refusalReason(gpu string) string {
	return map[string]string{"H100": "tier_32b_gpu_capacity_503", "A100": "tier_32b_capacity_503", "L4": "tier_8b_capacity_503", "T4": "tier_t4_capacity_503"}[gpu]
}

func (o ColabRefusalObservation) Validate() error {
	if o.SchemaVersion != "ar.colab_refusal.v1" || !nonempty(o.RunID) || !nonempty(o.ProblemID) || o.Epoch < 1 || o.Attempt < 1 || o.Attempt > 4 ||
		!sessionPattern.MatchString(o.SessionName) || !strings.HasPrefix(o.SessionName, "ar-leaf-"+digest([]byte(o.RunID))[:8]+"-") ||
		!slices.Contains(pinnedMatrix.Tiers[o.AttemptedTier].GPUCascadeOrder, o.AttemptedGPU) || o.NextCascadeReason != refusalReason(o.AttemptedGPU) ||
		!o.ZeroAssignmentsPreStop || !o.ZeroAssignmentsPostStop || !o.BalanceUnchanged || !validTime(o.TimestampUTC) {
		return errColabState
	}
	return nil
}

func (o ColabRefusalObservation) sameAttempt(v ColabRefusalObservation) bool {
	return o.SessionName == v.SessionName && o.Epoch == v.Epoch && o.AttemptedTier == v.AttemptedTier && o.AttemptedGPU == v.AttemptedGPU
}

func (c *ColabCUController) Refusals() []ColabRefusalObservation {
	c.refusalMu.Lock()
	defer c.refusalMu.Unlock()
	return slices.Clone(c.refusals)
}

// The host account lock serializes check and append. Re-sync even an existing
// row: recovery may have interrupted the writer immediately after Write.
func persistRefusal(d *PinnedDir, o ColabRefusalObservation) error {
	f, err := d.openRegular(refusalLog, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0600)
	if err != nil {
		return err
	}
	defer f.Close()
	st, err := f.Stat()
	if err != nil || st.Mode() != 0600 {
		return ErrUnsafePath
	}
	rows, err := readEvidence[ColabRefusalObservation](d, refusalLog)
	if err != nil {
		return err
	}
	found := false
	for _, prev := range rows {
		if prev.RunID != o.RunID || prev.ProblemID != o.ProblemID {
			return errColabState
		}
		if prev.sameAttempt(o) {
			if found || prev != o {
				return errColabState
			}
			found = true
		}
	}
	if !found {
		line, err := novelty.Canonical(o)
		if err != nil || st.Size()+int64(len(line))+1 > maxArtifact || d.checkFile(f, refusalLog) != nil {
			return errColabState
		}
		if _, err := f.Write(append(line, '\n')); err != nil {
			return err
		}
	}
	return errors.Join(f.Sync(), d.dir.Sync(), d.checkFile(f, refusalLog), d.Verify())
}

func (c *ColabCUController) discardRefusal(a *accountLock, d *PinnedDir, state ColabCUState, l colabLease) error {
	if f := state.InflightSession; f != nil && (!l.matches(f) || f.HighWaterSessionMCU != 0) {
		return errColabState
	}
	if l.Refusal == nil || l.Refusal.ProblemID != c.opts.Problem.ProblemID || l.RunID != c.opts.Problem.RunID {
		return errColabState
	}
	l.State = "capacity_refused"
	if err := a.saveLease(l); err != nil {
		return err
	}
	o := *l.Refusal
	if err := persistRefusal(d, o); err != nil {
		return err
	}
	c.refusalMu.Lock()
	if !slices.ContainsFunc(c.refusals, o.sameAttempt) {
		c.refusals = append(c.refusals, o)
	}
	c.refusalMu.Unlock()
	state.InflightSession = nil
	if err := saveCUState(d, state); err != nil {
		return err
	}
	return a.removeLease(l)
}

func (c *ColabCUController) freezeSettlement(a *accountLock, d *PinnedDir, state ColabCUState, l *colabLease) error {
	// Session duration ends at confirmed absence, not when the subsequent
	// account poll returns. The usage command has its own matrix deadline.
	now := c.now().UTC()
	u, usageErr := c.usage(context.Background())
	return c.freezeObservedSettlement(a, d, state, l, now, u, usageErr)
}

func (c *ColabCUController) freezeObservedSettlement(a *accountLock, d *PinnedDir, state ColabCUState, l *colabLease, now time.Time, u ColabUsage, usageErr error) error {
	f := state.InflightSession
	if !l.matches(f) || state.CompletedSessionsMCU != l.CompletedBeforeMCU {
		return errColabState
	}
	balance := f.StartBalanceMCU
	if usageErr == nil {
		balance = u.BalanceMCU
	}
	// Do not add the failed-poll increment again at teardown: settle the
	// greater of elapsed burn, observed debit and the last durable peak.
	if now.Before(colabTime(f.LastOKPollUTC)) || now.Sub(colabTime(f.StartedUTC)) == math.MaxInt64 {
		return errColabState
	}
	if usageErr == nil {
		if _, err := state.poll(now, u, true); err != nil {
			return err
		}
	}
	elapsed := ceilDiv(int64(now.Sub(colabTime(f.StartedUTC))), int64(time.Second))
	if elapsed > math.MaxInt64/f.rate() {
		return errColabState
	}
	r := l.identity()
	r.Phase, r.TimestampUTC = "session_settled", utcStamp(c.now())
	r.SessionStartedUTC, r.SessionStoppedUTC, r.ElapsedSec = f.StartedUTC, utcStamp(now), elapsed
	r.StartBalanceMCU, r.StopBalanceMCU, r.ConservativeRateMCUPerHr = f.StartBalanceMCU, balance, f.ConservativeRateMCUPerHr
	r.SessionCUMilli = max(f.StartBalanceMCU-balance, ceilDiv(elapsed*f.rate(), 3600), f.HighWaterSessionMCU)
	if r.EffectiveDtype == "uninitialized" {
		r.SessionCUMilli = max(r.SessionCUMilli, 1)
	}
	r.EgressEventSHA256 = r.EventDigest()
	l.State, l.Settlement = "settling", &r
	if err := saveCUState(d, state); err != nil {
		return err
	}
	return a.saveLease(*l)
}

// A replay at any boundary reuses the exact frozen stop, never a new balance
// poll. SessionName keys the lag ledger, and CompletedBeforeMCU disambiguates
// a state rename that reached disk before an interrupted egress append.
func (c *ColabCUController) postSettlement(a *accountLock, d *PinnedDir, l colabLease) error {
	if l.Settlement == nil || l.Validate() != nil {
		return errColabState
	}
	r := *l.Settlement
	state, err := loadCUState(d)
	if err != nil {
		return err
	}
	total := l.CompletedBeforeMCU + r.SessionCUMilli
	if state.InflightSession != nil {
		if !l.matches(state.InflightSession) || state.CompletedSessionsMCU != l.CompletedBeforeMCU || state.InflightSession.HighWaterSessionMCU > r.SessionCUMilli {
			return errColabState
		}
	} else if state.CompletedSessionsMCU != total {
		return errColabState
	}
	drop := max(0, r.StartBalanceMCU-r.StopBalanceMCU)
	unbilled := max(0, r.SessionCUMilli-l.Reservation.billed(drop))
	lag := AccountLagEntry{r.SessionName, r.RunID, unbilled, r.TimestampUTC, utcStamp(colabTime(r.TimestampUTC).Add(lagRetention))}
	if _, err := a.lag(c.now(), &lag); err != nil {
		return err
	}
	if state.InflightSession != nil {
		state.CompletedSessionsMCU = total
		state.HighWaterTotalMCU = max(state.HighWaterTotalMCU, total)
		state.InflightSession = nil
		if err := saveCUState(d, state); err != nil {
			return err
		}
	}
	rows, err := readColabRecords(d, r.RunID)
	if err != nil {
		return err
	}
	posted := false
	for _, row := range rows {
		if row.SessionName == r.SessionName && row.Phase == r.Phase {
			if posted || row.EgressEventSHA256 != r.EgressEventSHA256 {
				return errColabState
			}
			posted = true
		}
	}
	if !posted {
		if err := commitColabEvent(d, c.opts.Authority, r); err != nil {
			return err
		}
	} else {
		if _, err := replayColabRecords(d, rows); err != nil {
			return err
		}
		if err := reconcileLedger(d, c.opts.Authority, r.RunID, rows, true); err != nil {
			return err
		}
	}
	return a.removeLease(l)
}

type colabSession struct {
	c             *ColabCUController
	account       *accountLock
	stage         *PinnedDir
	model         ColabModel
	identity      ColabEgressRecord
	ctx           context.Context
	cancel        context.CancelCauseFunc
	newDone, done chan struct{}
	mu            sync.Mutex
	attemptMu     sync.Mutex // Owns the kernel I/O and intent through signed completion, never GPU stop.
	lease         colabLease
	state         ColabCUState
	lastTick      time.Time
	lastBalance   int64
	failures      int
	attempt       int
	refused       bool
	closeErr      error
}

func (c *ColabCUController) Start(ctx context.Context, callID string) error {
	_, err := c.start(ctx, callID)
	return err
}

func (c *ColabCUController) start(ctx context.Context, callID string) (*colabSession, error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.active != nil {
		if c.active.ctx.Err() != nil {
			return nil, context.Cause(c.active.ctx)
		}
		return c.active, nil
	}
	o := c.opts
	a, err := c.acquire(true)
	if err != nil {
		return nil, err
	}
	defer func() {
		if a != nil {
			_ = a.close()
		}
	}()
	if err = c.reconcileLocked(a); err != nil {
		return nil, err
	}
	if o.Stage4Mode != "blueprint_portfolio" {
		return nil, ErrColabDisabled
	}
	auth, err := admission.ResolveColabAuth(o.Problem, o.AllowColabProver)
	if err != nil {
		return nil, err
	}
	if !auth.Allowed {
		return nil, ErrColabDisallowed
	}
	if !callPattern.MatchString(callID) || o.Epoch < 1 || runCap(c.matrix.CUPolicy, o.Problem.Mode) == 0 {
		return nil, ErrInvalid
	}
	worker, err := pinnedColabWorker(o.RepoRoot)
	if err != nil {
		return nil, err
	}
	// A confirmed HTTP capacity refusal is the only retryable allocation
	// failure. Every new attempt repeats the assignment and budget guards.
	refused := map[string]bool{}
	for attempt := 1; attempt <= 4; attempt++ {
		if attempt > 1 {
			a, err = c.acquire(true)
			if err != nil {
				return nil, err
			}
			if err = c.reconcileLocked(a); err != nil {
				return nil, err
			}
		}
		s, err := c.reserve(ctx, a, auth.Source, callID, refused)
		if err != nil {
			return nil, err
		}
		a = nil // the watcher now owns the host lock through final settlement
		go s.watch()
		err = s.provision(worker)
		if err == nil {
			c.active = s
			return s, nil
		}
		s.cancel(err)
		<-s.done
		if !s.refused || s.closeErr != nil {
			return nil, errors.Join(err, s.closeErr)
		}
		refused[s.identity.GPU] = true
	}
	return nil, errCapacity503
}

func (c *ColabCUController) reserve(ctx context.Context, a *accountLock, source, callID string, refused map[string]bool) (*colabSession, error) {
	o := c.opts
	d, err := openStage(o.RunRoot, false)
	if err != nil {
		return nil, err
	}
	ok := false
	defer func() {
		if !ok {
			d.Close()
		}
	}()
	state, err := loadCUState(d)
	if err != nil || state.InflightSession != nil {
		return nil, errColabState
	}
	entries, err := readLedger(d, o.Authority.Policy, o.Problem.RunID)
	if err != nil {
		return nil, err
	}
	replayed, err := ReplayRunLedger(entries)
	if err != nil || !replayed.portfolio(RunLedgerEntry{Epoch: o.Epoch}) {
		return nil, ErrInvalid
	}
	rows, err := readColabRecords(d, o.Problem.RunID)
	if err != nil {
		return nil, err
	}
	evidence, err := replayColabRecords(d, rows)
	if err != nil || len(evidence.receipts) > 0 {
		return nil, errColabState
	}
	if err = reconcileLedger(d, o.Authority, o.Problem.RunID, rows, false); err != nil {
		return nil, err
	}
	var paid int64
	for _, session := range evidence.sessions {
		if !session.settled || session.first.Phase == "session_settled" {
			return nil, ErrRecoveryRequired
		}
	}
	for _, r := range evidence.last {
		if r.Phase != "complete" {
			return nil, ErrRecoveryRequired
		}
	}
	for _, model := range evidence.models {
		if model.paid > maxColabMCU-paid {
			return nil, errColabState
		}
		paid += model.paid
	}
	if paid != state.CompletedSessionsMCU {
		return nil, errColabState
	}
	name := "ar-leaf-" + digest([]byte(o.Problem.RunID))[:8] + "-" + callID[:8]
	if evidence.sessions[name] != nil || evidence.last[callID].CallID != "" {
		return nil, ErrInvalid
	}
	lag, err := a.lag(c.now(), nil)
	if err != nil {
		return nil, err
	}
	u, err := c.usage(ctx)
	if err != nil {
		return nil, err
	}
	if u.ActiveAssignments != 0 {
		return nil, ErrColabBusy
	}
	plan, err := colabCascadePlan(c.matrix, o.Problem.Mode, u.BalanceMCU, u.BalanceMCU-lag, state.HighWaterTotalMCU, refused)
	if err != nil {
		return nil, err
	}
	index := slices.IndexFunc(plan, func(target colabCascadeTarget) bool { return !refused[target.GPU] })
	if index < 0 {
		return nil, errCapacity503
	}
	choice := plan[index]
	tier := c.matrix.Tiers[choice.TierName]
	gpu := choice.GPU
	ticks, err := pidStartTicks(os.Getpid())
	if err != nil {
		return nil, err
	}
	now := c.now()
	f := InflightSession{
		SessionName: name, TierName: choice.TierName, GPU: gpu, ReservedMCU: tier.ReserveMarginMCU,
		StartBalanceMCU: u.BalanceMCU, StartPriorLagMCU: lag, StartedUTC: utcStamp(now), LastOKPollUTC: utcStamp(now),
		ConservativeRateMCUPerHr: tier.ConservativeCUPerHrMCU, MaxObservedRateMCU: u.UsageRateMCU,
	}
	l := colabLease{
		State: "creating", PID: os.Getpid(), PIDStartTicks: ticks, RunID: o.Problem.RunID, SessionName: name, Epoch: o.Epoch,
		AuthorizationSource: source, GPUCascadeReason: choice.GPUCascadeReason, EffectiveDtype: "uninitialized",
		CompletedBeforeMCU: state.CompletedSessionsMCU, Reservation: f,
	}
	state.InflightSession = &f
	if err := a.saveLease(l); err != nil {
		return nil, err
	}
	if err := saveCUState(d, state); err != nil {
		return nil, errors.Join(err, a.removeLease(l))
	}
	work, cancel := context.WithCancelCause(ctx)
	ok = true
	return &colabSession{
		c: c, account: a, stage: d, model: c.matrix.Models[tier.ModelKey], identity: l.identity(),
		ctx: work, cancel: cancel, newDone: make(chan struct{}), done: make(chan struct{}),
		lease: l, state: state, attempt: len(refused) + 1, lastTick: now, lastBalance: u.BalanceMCU,
	}, nil
}

func (s *colabSession) provision(worker []byte) error {
	_, err := s.c.command(s.ctx, "new", "-s", s.identity.SessionName, "--gpu", s.identity.GPU)
	close(s.newDone)
	if err != nil {
		return err
	}
	mode, err := s.initKernel(worker)
	if err != nil {
		return err
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if err := s.ctx.Err(); err != nil {
		return err
	}
	s.identity.EffectiveDtype = mode
	s.lease.EffectiveDtype, s.lease.State = mode, "active"
	return s.account.saveLease(s.lease)
}

// Called under attemptMu. After cancellation no new attempt may touch the
// stage or account, even if it was queued before shutdown began.
func (s *colabSession) attemptReady(ctx context.Context) error {
	if err := context.Cause(s.ctx); err != nil {
		return err
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	return s.account.verify()
}

func (s *colabSession) tick() error {
	tick := s.c.now()
	u, usageErr := s.c.usage(s.ctx)
	s.mu.Lock()
	defer s.mu.Unlock()
	now := s.c.now()
	// A syntactically valid rollback of both high-water marks must also
	// stop paid work. No other writer may advance this run under our lock.
	prev, err := loadCUState(s.stage)
	if err != nil || prev.InflightSession == nil || *prev.InflightSession != *s.state.InflightSession ||
		prev.HighWaterTotalMCU != s.state.HighWaterTotalMCU || prev.CompletedSessionsMCU != s.state.CompletedSessionsMCU ||
		tick.Before(s.lastTick) || now.Before(tick) {
		return errColabState
	}
	since := ceilDiv(int64(tick.Sub(s.lastTick)), int64(time.Second))
	s.lastTick = tick
	if usageErr != nil {
		s.failures++
	} else {
		s.failures = 0
		s.lastBalance = u.BalanceMCU
	}
	unbilled, err := s.state.poll(now, u, usageErr == nil)
	if err != nil {
		return err
	}
	if err := saveCUState(s.stage, s.state); err != nil {
		return err
	}
	lag, err := s.account.lag(now, nil)
	if err != nil {
		return err
	}
	m := s.c.matrix
	f := s.state.InflightSession
	margin := dynamicMarginMCU(m, m.Tiers[f.TierName], f.rate(), since)
	effective := s.lastBalance - unbilled - lag
	if s.state.HighWaterTotalMCU+margin >= runCap(m.CUPolicy, s.c.opts.Problem.Mode) || effective-margin <= m.CUPolicy.AccountReserveFloorMCU || s.failures >= 2 {
		return ErrColabBudget
	}
	return nil
}

func (s *colabSession) watch() {
	defer close(s.done)
	ticker := time.NewTicker(time.Duration(s.c.matrix.CUPolicy.PollIntervalSec) * time.Second)
	defer ticker.Stop()
	for s.ctx.Err() == nil {
		select {
		case <-s.ctx.Done():
		case <-ticker.C:
			if err := s.tick(); err != nil {
				s.cancel(err)
			}
		}
	}
	<-s.newDone
	s.mu.Lock()
	defer s.mu.Unlock()
	s.closeErr = s.finish()
	if s.closeErr == nil {
		// Finish the shutdown inventory before handing the account to another
		// run. Reacquiring here could race its legitimate new assignment.
		s.closeErr = s.c.reconcileLocked(s.account)
	}
	s.closeErr = errors.Join(s.closeErr, s.stage.Close(), s.account.close())
}

func (s *colabSession) finish() error {
	// Stop and freeze the bill at confirmed absence, even if a local compiler
	// is still unwinding. Only publication and descriptor close must wait.
	err := s.stopAndFreeze()
	s.attemptMu.Lock()
	defer s.attemptMu.Unlock()
	if err != nil || s.refused {
		return err
	}
	return s.c.postSettlement(s.account, s.stage, s.lease)
}

func (s *colabSession) stopAndFreeze() error {
	l := &s.lease
	l.State = "stopping"
	journalErr := s.account.saveLease(*l)
	capacity := errors.Is(context.Cause(s.ctx), errCapacity503) && s.state.InflightSession.HighWaterSessionMCU == 0
	preStopRefused := false
	if capacity {
		u, errU := s.c.usage(context.Background())
		raw, errS := s.c.sessions(context.Background())
		preStopRefused = errU == nil && errS == nil && u.ActiveAssignments == 0 && u.BalanceMCU == l.Reservation.StartBalanceMCU &&
			sessionAbsent(raw, s.c.matrix.Transport, l.SessionName)
		if !preStopRefused && errU == nil {
			// Preserve even a transient pre-stop debit in the high water.
			_, pollErr := s.state.poll(s.c.now(), u, true)
			journalErr = errors.Join(journalErr, pollErr, saveCUState(s.stage, s.state))
		}
	}
	// A failed local write must never prevent release of a billable VM.
	if err := s.c.stop(l.SessionName); err != nil {
		return errors.Join(err, journalErr)
	}
	if journalErr != nil {
		return journalErr
	}
	if preStopRefused {
		stopped := s.c.now().UTC()
		u, err := s.c.usage(context.Background())
		if err == nil && u.ActiveAssignments == 0 && u.BalanceMCU == l.Reservation.StartBalanceMCU {
			s.refused = true
			l.Refusal = &ColabRefusalObservation{
				SchemaVersion: "ar.colab_refusal.v1", RunID: l.RunID, ProblemID: s.c.opts.Problem.ProblemID,
				Epoch: l.Epoch, Attempt: s.attempt, SessionName: l.SessionName, AttemptedTier: l.Reservation.TierName,
				AttemptedGPU: l.Reservation.GPU, NextCascadeReason: refusalReason(l.Reservation.GPU),
				ZeroAssignmentsPreStop: true, ZeroAssignmentsPostStop: true, BalanceUnchanged: true, TimestampUTC: utcStamp(s.c.now()),
			}
			return s.c.discardRefusal(s.account, s.stage, s.state, *l)
		}
		return s.c.freezeObservedSettlement(s.account, s.stage, s.state, l, stopped, u, err)
	}
	return s.c.freezeSettlement(s.account, s.stage, s.state, l)
}

func (c *ColabCUController) Close() error {
	c.mu.Lock()
	defer c.mu.Unlock()
	var result error
	if s := c.active; s != nil {
		s.cancel(errBatchClosed)
		<-s.done
		result = s.closeErr
		if cause := context.Cause(s.ctx); !errors.Is(cause, errBatchClosed) {
			result = errors.Join(result, cause)
		}
		c.active = nil
		return result
	}
	return c.reconcileExisting()
}
