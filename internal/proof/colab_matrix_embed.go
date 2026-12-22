package proof

import (
	_ "embed"
	"encoding/json/jsontext"
	"fmt"
	"regexp"
	"slices"

	"autoresearcher/internal/novelty"
)

//go:embed colab_runtime_matrix.json
var colabMatrixJSON []byte

// The worker module (colab_worker_pin.go) installs ColabWorkerScriptSHA256
// here at package initialization. Never trust a pin supplied by a run. Without
// that module the empty pin fails closed for all inference, not for teardown.
var colabWorkerScriptSHA256 string

type ColabRuntimeMatrix struct {
	SchemaVersion         string                `json:"schema_version"`
	MeasuredUTC           string                `json:"measured_utc"`
	ColabCLIVersionTested string                `json:"colab_cli_version_tested"`
	EligibleGPUsObserved  []string              `json:"eligible_gpus_observed"`
	Transport             ColabTransport        `json:"transport"`
	CUPolicy              ColabCUPolicy         `json:"cu_policy"`
	Models                map[string]ColabModel `json:"models"`
	Tiers                 map[string]ColabTier  `json:"tiers"`
}

type ColabTransport struct {
	Mode                           string            `json:"mode"`
	AllowColabURL                  bool              `json:"allow_colab_url"`
	KernelPersistentAcrossExec     bool              `json:"kernel_persistent_across_exec"`
	AssignEnv                      map[string]string `json:"assign_env"`
	BannerStrippingRequired        bool              `json:"banner_stripping_required"`
	BannerPrefixes                 []string          `json:"banner_prefixes"`
	SessionsActiveRegex            string            `json:"sessions_active_regex"`
	SessionsEmptyMarker            string            `json:"sessions_empty_marker"`
	UsageBalanceRegex              string            `json:"usage_balance_regex"`
	UsageRateRegex                 string            `json:"usage_rate_regex"`
	UsageAssignmentsRegex          string            `json:"usage_assignments_regex"`
	RemoteSelfDestructAPI          string            `json:"remote_self_destruct_api"`
	RemoteSelfDestructVerifiedLive bool              `json:"remote_self_destruct_verified_live"`
	SubcommandTimeoutsSec          struct {
		Usage        int64 `json:"usage"`
		Sessions     int64 `json:"sessions"`
		New          int64 `json:"new"`
		Upload       int64 `json:"upload"`
		ExecInit     int64 `json:"exec_init"`
		ExecGenerate int64 `json:"exec_generate"`
		Download     int64 `json:"download"`
		Stop         int64 `json:"stop"`
	} `json:"subcommand_timeouts_sec"`
}

type ColabCUPolicy struct {
	Unit                      string `json:"unit"`
	DownscaleThresholdMCU     int64  `json:"downscale_threshold_mcu"`
	AccountReserveFloorMCU    int64  `json:"account_reserve_floor_mcu"`
	StandardRunCapMCU         int64  `json:"standard_run_cap_mcu"`
	MoonshotRunCapMCU         int64  `json:"moonshot_run_cap_mcu"`
	AllowBudgetDowngradeTo8B  bool   `json:"allow_budget_downgrade_to_8b"`
	Allow503CascadeTo8B       bool   `json:"allow_503_cascade_to_8b"`
	AllowBudgetDowngradeToT4  bool   `json:"allow_budget_downgrade_to_t4"`
	Allow503CascadeToT4       bool   `json:"allow_503_cascade_to_t4"`
	PollIntervalSec           int64  `json:"poll_interval_sec"`
	RemoteIdleSelfDestructSec int64  `json:"remote_idle_self_destruct_sec"`
	RemoteWallSelfDestructSec int64  `json:"remote_wall_self_destruct_sec"`
	ObservedBillingLagSec     int64  `json:"observed_billing_lag_sec"`
}

type ColabModel struct {
	HFRepo             string `json:"hf_repo"`
	HFRevisionSHA      string `json:"hf_revision_sha"`
	Architecture       string `json:"architecture"`
	Gated              bool   `json:"gated"`
	SafetensorsShards  int    `json:"safetensors_shards"`
	TotalWeightBytes   int64  `json:"total_weight_bytes,omitzero"`
	DefaultMaxModelLen int    `json:"default_max_model_len"`
	SamplingDefaults   struct {
		Temperature     float64 `json:"temperature"`
		TopP            float64 `json:"top_p"`
		TopK            int     `json:"top_k"`
		MaxTokens       int     `json:"max_tokens"`
		PassNStandard   int     `json:"pass_n_standard"`
		PassNMoonshot   int     `json:"pass_n_moonshot"`
		MaxRepairRounds int     `json:"max_repair_rounds"`
	} `json:"sampling_defaults"`
}

type ColabTier struct {
	ModelKey               string            `json:"model_key"`
	GPUCascadeOrder        []string          `json:"gpu_cascade_order"`
	CapacityFallbackTier   string            `json:"capacity_fallback_tier"`
	PrecisionRules         map[string]string `json:"precision_rules"`
	MeasuredCUPerHrMCU     int64             `json:"measured_cu_per_hr_mcu,omitzero"`
	ConservativeCUPerHrMCU int64             `json:"conservative_cu_per_hr_mcu"`
	ReserveMarginMCU       int64             `json:"reserve_margin_mcu"`
	NextPollMarginMCU      int64             `json:"next_poll_margin_mcu"`
	TeardownMarginMCU      int64             `json:"teardown_margin_mcu"`
	PreflightStatus        string            `json:"preflight_status"`
	// Historical measurements are descriptive, never routing or billing inputs.
	PreflightProbes  jsontext.Value `json:"preflight_probes,omitzero"`
	LiveMeasurements jsontext.Value `json:"live_measurements,omitzero"`
}

func (t ColabTransport) valid() bool {
	if t.Mode != "colab_oauth2_upload_exec_download" || t.AllowColabURL || !t.KernelPersistentAcrossExec ||
		!t.RemoteSelfDestructVerifiedLive || t.RemoteSelfDestructAPI != "google.colab.runtime.unassign" || !nonempty(t.SessionsEmptyMarker) {
		return false
	}
	for _, pattern := range []string{t.SessionsActiveRegex, t.UsageBalanceRegex, t.UsageRateRegex, t.UsageAssignmentsRegex} {
		if re, err := regexp.Compile(pattern); err != nil || re.NumSubexp() < 1 {
			return false
		}
	}
	s := t.SubcommandTimeoutsSec
	return min(s.Usage, s.Sessions, s.New, s.Upload, s.ExecInit, s.ExecGenerate, s.Download, s.Stop) > 0 && s.New <= 720-s.ExecInit
}

func (p ColabCUPolicy) valid() bool {
	return p.Unit == "milli_cu" && p.DownscaleThresholdMCU == 1_375_000 && p.AccountReserveFloorMCU == 50_000 &&
		p.StandardRunCapMCU == 30_000 && p.MoonshotRunCapMCU == 80_000 && !p.AllowBudgetDowngradeTo8B && p.Allow503CascadeTo8B &&
		!p.AllowBudgetDowngradeToT4 && p.Allow503CascadeToT4 &&
		p.PollIntervalSec > 0 && p.PollIntervalSec < p.RemoteIdleSelfDestructSec && p.RemoteIdleSelfDestructSec < p.RemoteWallSelfDestructSec
}

var hfRevision = regexp.MustCompile(`^[0-9a-f]{40}$`)

func (m ColabRuntimeMatrix) validTier(size, vram string, gpus []string) bool {
	t := m.Tiers["tier_"+size+"b"]
	model := m.Models[t.ModelKey]
	if t.ModelKey != "goedel_v2_"+size+"b" || model.HFRepo != "Goedel-LM/Goedel-Prover-V2-"+size+"B" ||
		!hfRevision.MatchString(model.HFRevisionSHA) || model.Gated || !slices.Equal(t.GPUCascadeOrder, gpus) {
		return false
	}
	if len(t.PrecisionRules) != 2 || t.PrecisionRules["vram_ge_"+vram+"gb_sm_ge_89"] != "fp8_per_tensor" ||
		t.PrecisionRules["vram_ge_"+vram+"gb_sm_lt_89"] != "bfloat16" {
		return false
	}
	return min(t.ConservativeCUPerHrMCU, t.ReserveMarginMCU, t.NextPollMarginMCU, t.TeardownMarginMCU) > 0 &&
		t.ConservativeCUPerHrMCU >= t.MeasuredCUPerHrMCU && model.SamplingDefaults.MaxRepairRounds == 3
}

func (m ColabRuntimeMatrix) validT4Tier() bool {
	t := m.Tiers["tier_t4"]
	model := m.Models[t.ModelKey]
	s := model.SamplingDefaults
	return t.ModelKey == "kimina_rl_1_7b" && model.HFRepo == "AI-MO/Kimina-Prover-RL-1.7B" &&
		model.HFRevisionSHA == "1dfd2228afcc35b16eb008a81dfc2b2707750f78" && !model.Gated &&
		model.Architecture == "Qwen3ForCausalLM" && model.SafetensorsShards == 1 && model.TotalWeightBytes == 4063515640 &&
		model.DefaultMaxModelLen == 16384 && s.MaxTokens == 2048 && s.PassNStandard == 16 && s.PassNMoonshot == 16 && s.MaxRepairRounds == 3 &&
		slices.Equal(t.GPUCascadeOrder, []string{"T4"}) && len(t.PrecisionRules) == 1 && t.PrecisionRules["vram_ge_14gb_sm_ge_75"] == "float16" &&
		min(t.MeasuredCUPerHrMCU, t.ReserveMarginMCU, t.NextPollMarginMCU, t.TeardownMarginMCU) > 0 &&
		t.ConservativeCUPerHrMCU >= t.MeasuredCUPerHrMCU && t.CapacityFallbackTier == "" && t.PreflightStatus == "verified_live"
}

func (m ColabRuntimeMatrix) Validate() error {
	if m.SchemaVersion != "ar.colab_runtime_matrix.v2" || !validTime(m.MeasuredUTC) || !m.Transport.valid() || !m.CUPolicy.valid() {
		return fmt.Errorf("%w: Colab runtime or CU policy", ErrInvalid)
	}
	if len(m.Models) != 3 || len(m.Tiers) != 3 || !m.validT4Tier() || !m.validTier("8", "20", []string{"L4"}) || !m.validTier("32", "75", []string{"H100", "A100"}) {
		return fmt.Errorf("%w: Colab model or tier", ErrInvalid)
	}
	small, large := m.Tiers["tier_8b"], m.Tiers["tier_32b"]
	t4 := m.Tiers["tier_t4"]
	if t4.ReserveMarginMCU > small.ReserveMarginMCU || small.ReserveMarginMCU > large.ReserveMarginMCU ||
		t4.ConservativeCUPerHrMCU > small.ConservativeCUPerHrMCU || small.ConservativeCUPerHrMCU > large.ConservativeCUPerHrMCU {
		return fmt.Errorf("%w: Colab tier cost ordering", ErrInvalid)
	}
	if small.PreflightStatus != "verified_live" || small.CapacityFallbackTier != "tier_t4" || large.CapacityFallbackTier != "tier_8b" ||
		!oneOf(large.PreflightStatus, "pending_live_preflight_503", "verified_live") {
		return fmt.Errorf("%w: Colab preflight", ErrInvalid)
	}
	return nil
}

// LoadColabRuntimeMatrix returns an independent copy. No caller can modify the
// pinned allowlist used by offline replay by mutating a map in its own copy.
func LoadColabRuntimeMatrix() (ColabRuntimeMatrix, error) {
	var m ColabRuntimeMatrix
	if err := novelty.Decode(colabMatrixJSON, &m); err != nil {
		return ColabRuntimeMatrix{}, err
	}
	return m, m.Validate()
}

var pinnedMatrix, matrixError = LoadColabRuntimeMatrix()

// Replay checks hardware identity, not current capacity. Provisioning must also
// require verified_live. The precision rule follows the GPU's SM generation.
func colabRate(repo, revision, gpu, dtype string) int64 {
	if matrixError != nil {
		return 0
	}
	for _, tier := range pinnedMatrix.Tiers {
		m := pinnedMatrix.Models[tier.ModelKey]
		if m.HFRepo != repo || m.HFRevisionSHA != revision || !slices.Contains(tier.GPUCascadeOrder, gpu) {
			continue
		}
		if dtype == "uninitialized" || gpu == "A100" && dtype == "bfloat16" ||
			oneOf(gpu, "H100", "L4") && dtype == "fp8_per_tensor" || gpu == "T4" && dtype == "float16" {
			return tier.ConservativeCUPerHrMCU
		}
	}
	return 0
}
