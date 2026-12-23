#!/usr/bin/env bash
# Local OPR-02 check using the pinned toolchain and a populated Lake cache.
# The demo sources this function under its own process-group deadline.
verify_lean_axioms() (
    set -euo pipefail
    if [ -d "$HOME/.elan/bin" ]; then export PATH="$HOME/.elan/bin:$PATH"; fi
    export TMPDIR="$HOME/.local/state/autoresearcher/tmp"
    export TMP="$TMPDIR" TEMP="$TMPDIR"
    export LAKE_NO_CACHE=true GIT_ALLOW_PROTOCOL=file
    mkdir -p -- "$TMPDIR"
    script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
    lean_guard=$(realpath -- "${AR_LEAN_GUARD_BIN:-$script_dir/ar-lean-guard}")
    cd -- "$script_dir/../verification/lean"
    log=$(mktemp "$TMPDIR/advisor-lake.XXXXXXXX")
    trap 'rm -f -- "$log"' EXIT

    if grep -nEw 'sorry|admit|sorryAx' AroProofs/{BridgeZonotopeEnvelope,Inventory,P5ZonotopeExactness,P6*,P7GeneratorHierarchy}.lean; then
        echo 'Proof placeholder in the demo sources' >&2; exit 1
    else
        [[ $? == 1 ]] || exit 1  # grep error, not a clean scan
    fi
    if ! "$lean_guard" -- lake build AroProofs.BridgeZonotopeEnvelope AroProofs.P6SupportFrontier AroProofs.P6CoupledAdaptivityGap AroProofs.P5ZonotopeExactness AroProofs.P7GeneratorHierarchy AroProofs.Inventory >"$log" 2>&1; then
        tail -40 "$log" >&2; exit 1
    fi
    if grep -nEw 'sorryAx|sorry' "$log"; then
        echo 'Proof placeholder in Lake diagnostics' >&2; exit 1
    else
        [[ $? == 1 ]] || exit 1
    fi

    # Do not infer success from replayed log lines or from a declaration count.
    # Query the compiled environment afresh (collectAxioms powers #print axioms).
    "$lean_guard" -- lake env lean --stdin <<'LEAN' | tee "$log"
import AroProofs.Inventory
open Lean in
run_cmd do
  let env ← getEnv
  let envelope := "AroProofs.BridgeZonotopeEnvelope."
  let groups := [
    (envelope, ["Row.value_cons", "Row.pair_value", "step_exact", "project_exact",
      "project_level_nonpos", "frozen_level_nonpos", "frozen_project_exact",
      "prefix_support_attained", "envelopeAt_iff_vertex", "envelopeAt_iff_policy",
      "envelope_eq_vertex", "envelope_eq_aro", "envelope_eq_source", "nominalFloor_le",
      "two_sided_certificate"]),
    ("_private." ++ envelope ++ "0." ++ envelope, ["interval_witness", "terminal_value",
      "box_value", "frozen_spec", "corner_apply", "value_translate"]),
    ("AroProofs.P6.", ["blind_column_lower", "blind_zero_cost_lower", "staticStock_affine",
      "staticStock_support", "staticStock_feasible", "staticStock_worst", "lag_feasible",
      "capped_feasible", "lag_worst", "capped_worst", "lag_affine", "lag_support_card",
      "adaptive_lower", "buffered_zero", "buffered_causal", "buffered_covers",
      "buffered_inc_before", "buffered_inc_terminal", "buffered_raw_nonneg",
      "buffered_cost_of_balance", "buffered_cost", "bufferRawAffine_eq", "bufferRawSupport_le",
      "demand_prefix", "normalized_covers", "raw_cost_of_agreement", "raw_cost_normalized",
      "affine_causal", "sparse_value_lower", "static_value", "adaptive_value", "sparse_bracket",
      "terminal_buffer_exact", "refuted_parent_c83f2a6"])]
  let names := groups.flatMap fun (pre, xs) => xs.map fun x => (pre ++ x).toName
  unless names.length == 55 && names.eraseDups.length == 55 do throwError "bad demo manifest"
  let p5 := ["transport_level", "corner_defect_zero", "adr_exact_of_generator_alignment",
    "adr_additive_gap", "adr_relative_gap", "corner_markov_selection"].map fun x =>
    ("AroProofs.P5ZonotopeExactness." ++ x).toName
  unless p5.eraseDups.length == 6 do throwError "bad P5 manifest"
  let timing := [``AroProofs.P6CoupledAdaptivityGap.one_closure_is_static,
    ``AroProofs.P6CoupledAdaptivityGap.one_closure_levels_eq,
    ``AroProofs.P6CoupledAdaptivityGap.coupling_witness,
    ``AroProofs.P6CoupledAdaptivityGap.load_reset,
    ``AroProofs.P6CoupledAdaptivityGap.window_head,
    ``AroProofs.P6CoupledAdaptivityGap.rollout_inputs_ok,
    ``AroProofs.P6CoupledAdaptivityGap.adaptive_minimum,
    ``AroProofs.P6CoupledAdaptivityGap.static_minimum,
    ``AroProofs.P6CoupledAdaptivityGap.one_purchase_minimum,
    ``AroProofs.P6CoupledAdaptivityGap.strict_dimension_gap]
  unless timing.eraseDups.length == 10 do throwError "bad timing manifest"
  let p7 := [``AroProofs.P7GeneratorHierarchy.feature_dimension_bound,
    ``AroProofs.P7GeneratorHierarchy.lifted_policy_causal,
    ``AroProofs.P7GeneratorHierarchy.policy_embedding,
    ``AroProofs.P7GeneratorHierarchy.worst_case_monotone]
  unless p7.eraseDups.length == 4 do throwError "bad P7 manifest"
  for n in names ++ p5 ++ timing ++ p7 do
    let some (.thmInfo _) := env.find? n | throwError m!"missing theorem: {n}"
    let axioms ← collectAxioms n
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
      throwError m!"nonstandard axiom dependency: {n}: {axioms}"
  logInfo "4/4 generator hierarchy theorems: standard axioms only."
  logInfo "10/10 coupled timing theorems: standard axioms only."
  logInfo "6/6 named P5 theorems: standard axioms only."
  logInfo "55/55 named theorems: 15 public + 6 private envelope, 34 public P6; standard axioms only."
LEAN
    grep -Fxq '4/4 generator hierarchy theorems: standard axioms only.' "$log"
    grep -Fxq '10/10 coupled timing theorems: standard axioms only.' "$log"
    grep -Fxq '6/6 named P5 theorems: standard axioms only.' "$log"
    grep -Fxq '55/55 named theorems: 15 public + 6 private envelope, 34 public P6; standard axioms only.' "$log"
)

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
    exec timeout --kill-after=2s 70s bash -c 'source "$1"; verify_lean_axioms' _ "$0"
fi
