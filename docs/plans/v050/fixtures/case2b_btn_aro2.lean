import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators

namespace Challenge

/-- Ben-Tal-Nemirovski (2004) two-stage Adjustable Robust Optimization (ARO)
    Affinely Adjustable Robust Counterpart (AARC) over an L2-ellipsoidal
    uncertainty set `U_rho = {zeta : Fin m -> R | sum_i zeta_i^2 <= rho^2}`:
    (1) Exact SOCP equivalence between the semi-infinite adjustable constraint
        and its deterministic conic counterpart for every affine recourse `w`;
    (2) Strict conservatism reduction: choosing `w_i = -a0 i` achieves zero
        robust safety margin, strictly improving over static RO (`w = 0`)
        whenever `0 < sum_i (a0 i)^2`. -/
def btn_aro2_ellipsoidal_aarc_duality : Prop :=
  ∀ (m : ℕ) (ρ : ℝ) (d₀ y₀ : ℝ) (a₀ w : Fin m → ℝ),
    0 < ρ →
    ((∀ ζ : Fin m → ℝ, (∑ i : Fin m, (ζ i) ^ 2) ≤ ρ ^ 2 →
        d₀ + y₀ + ∑ i : Fin m, (a₀ i + w i) * ζ i ≤ 0) ↔
      d₀ + y₀ + ρ * Real.sqrt (∑ i : Fin m, (a₀ i + w i) ^ 2) ≤ 0) ∧
    (0 < (∑ i : Fin m, (a₀ i) ^ 2) →
      ρ * Real.sqrt (∑ i : Fin m, (a₀ i + (-a₀ i)) ^ 2) <
      ρ * Real.sqrt (∑ i : Fin m, (a₀ i + 0) ^ 2))

end Challenge
