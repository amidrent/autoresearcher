package proof

import (
	"bytes"
	"testing"
)

func TestColabRuntimeMatrixMatchesDocs(t *testing.T) {
	const dir = "../../docs/plans/v050/"
	if !bytes.Equal(colabMatrixJSON, readTest(t, dir+"COLAB_RUNTIME_MATRIX.json")) || digest(colabMatrixJSON) != "4c7d07a5a4e80bc6066628492824301e659c81a6716931d3fbfdfe03b45c18c5" {
		t.Fatal("runtime matrix differs from frozen preflight")
	}
	if digest(readTest(t, dir+"fixtures/case2b_btn_aro2.lean")) != "fef359cdeabead03b6e80a886fe1152304dbc9c244434a15773d532bd88e0008" {
		t.Fatal("changed Case 2(b) fixture")
	}
	m, err := LoadColabRuntimeMatrix()
	must(t, err)
	if m.Tiers["tier_32b"].PreflightStatus != "pending_live_preflight_503" || m.CUPolicy.PollIntervalSec != 180 {
		t.Fatal("preflight status or poll interval drift")
	}
	for _, tc := range []struct {
		size, gpu, dtype string
		rate             int64
	}{
		{"8b", "L4", "fp8_per_tensor", 3000}, {"32b", "H100", "fp8_per_tensor", 15000},
		{"32b", "A100", "bfloat16", 15000}, {"8b", "A100", "bfloat16", 0},
		{"32b", "A100", "fp8_per_tensor", 0}, {"32b", "G4", "fp8_per_tensor", 0},
	} {
		model := m.Models["goedel_v2_"+tc.size]
		if colabRate(model.HFRepo, model.HFRevisionSHA, tc.gpu, tc.dtype) != tc.rate {
			t.Fatal(tc)
		}
	}
}

func TestColabMatrixRejectsPolicyDrift(t *testing.T) {
	for _, mutate := range []func(*ColabRuntimeMatrix){
		func(m *ColabRuntimeMatrix) { m.SchemaVersion = "v1" },
		func(m *ColabRuntimeMatrix) { m.Transport.AllowColabURL = true },
		func(m *ColabRuntimeMatrix) { m.Transport.UsageRateRegex = "[" },
		func(m *ColabRuntimeMatrix) { m.Transport.SubcommandTimeoutsSec.New++ },
		func(m *ColabRuntimeMatrix) { m.CUPolicy.AllowBudgetDowngradeTo8B = true },
		func(m *ColabRuntimeMatrix) { m.Tiers["tier_32b"].GPUCascadeOrder[0] = "G4" },
		func(m *ColabRuntimeMatrix) { delete(m.Tiers["tier_8b"].PrecisionRules, "vram_ge_20gb_sm_ge_89") },
		func(m *ColabRuntimeMatrix) { delete(m.Models, "goedel_v2_8b") },
		func(m *ColabRuntimeMatrix) {
			tier := m.Tiers["tier_32b"]
			tier.PreflightStatus = "unknown"
			m.Tiers["tier_32b"] = tier
		},
	} {
		m, err := LoadColabRuntimeMatrix()
		must(t, err)
		mutate(&m)
		if m.Validate() == nil || pinnedMatrix.Validate() != nil {
			t.Fatal("invalid or aliased matrix")
		}
	}
}
