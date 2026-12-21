import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Challenge

/-- Componentwise box disturbance set `[-r_t, r_t]` over horizon `T`. -/
def BoxDist (T : ℕ) (r : Fin T → ℝ) : Set (Fin T → ℝ) :=
  {w | ∀ t : Fin T, |w t| ≤ r t}

/-- Corner disturbances `w_t ∈ {-r_t, +r_t}` of the horizon-`T` box. -/
def BoxCorners (T : ℕ) (r : Fin T → ℝ) : Set (Fin T → ℝ) :=
  {w | ∀ t : Fin T, w t = r t ∨ w t = -r t}

/-- Discrete-time linear control trajectory `x_{t+1} = a_t x_t + b_t u_t + d_t w_t`. -/
def stateTraj (T : ℕ) (a b d : Fin T → ℝ) (x0 : ℝ) (u w : Fin T → ℝ) : Fin (T + 1) → ℝ :=
  Fin.induction x0 (fun t prev => a t * prev + b t * u t + d t * w t)

/-- Strictly causal (non-anticipative) feedback policy `u_t = π_t(w_0, …, w_{t-1})`. -/
def IsCausal (T : ℕ) (π : (Fin T → ℝ) → (Fin T → ℝ)) : Prop :=
  ∀ w₁ w₂ : Fin T → ℝ, ∀ t : Fin T,
    (∀ s : Fin T, s.val < t.val → w₁ s = w₂ s) → π w₁ t = π w₂ t

/-- Causal affine disturbance feedback policy (ADR) with strictly lower-triangular gain `K`. -/
def IsCausalAffine (T : ℕ) (π : (Fin T → ℝ) → (Fin T → ℝ)) : Prop :=
  ∃ (u0 : Fin T → ℝ) (K : Fin T → Fin T → ℝ),
    (∀ t s : Fin T, t.val ≤ s.val → K t s = 0) ∧
    ∀ (w : Fin T → ℝ) (t : Fin T), π w t = u0 t + ∑ s : Fin T, K t s * w s

/-- Open-loop static control policy independent of realized disturbances. -/
def IsStatic (T : ℕ) (π : (Fin T → ℝ) → (Fin T → ℝ)) : Prop :=
  ∃ u0 : Fin T → ℝ, ∀ w : Fin T → ℝ, π w = u0

/-- Stagewise plus terminal L1 robust tracking/control cost for realization `w`. -/
def trajCost (T : ℕ) (a b d q c : Fin T → ℝ) (qT x0 : ℝ)
    (π : (Fin T → ℝ) → (Fin T → ℝ)) (w : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T,
      (q t * |stateTraj T a b d x0 (π w) w t.castSucc| + c t * |π w t|)) +
    qT * |stateTraj T a b d x0 (π w) w (Fin.last T)|

/-- Worst-case cost certificate over an arbitrary disturbance set `U`. -/
def AchievesOn (T : ℕ) (a b d q c : Fin T → ℝ) (qT x0 M : ℝ)
    (U : Set (Fin T → ℝ)) (π : (Fin T → ℝ) → (Fin T → ℝ)) : Prop :=
  ∀ w ∈ U, trajCost T a b d q c qT x0 π w ≤ M

/-- Multi-stage OC-to-ARO transfer hierarchy, strict static-vs-ADR separation for every
    horizon `T ≥ 2`, and exact extreme-point vertex reduction for causal affine policies. -/
def aro_multistage_causal_transfer_hierarchy : Prop :=
  (∀ (T : ℕ) (a b d q c r : Fin T → ℝ) (qT x0 M : ℝ),
    (∃ π, IsStatic T π ∧ AchievesOn T a b d q c qT x0 M (BoxDist T r) π) →
    (∃ π, IsCausalAffine T π ∧ AchievesOn T a b d q c qT x0 M (BoxDist T r) π)) ∧
  (∀ (T : ℕ) (a b d q c r : Fin T → ℝ) (qT x0 M : ℝ),
    (∃ π, IsCausalAffine T π ∧ AchievesOn T a b d q c qT x0 M (BoxDist T r) π) →
    (∃ π, IsCausal T π ∧ AchievesOn T a b d q c qT x0 M (BoxDist T r) π)) ∧
  (∀ (T : ℕ), 2 ≤ T →
    ∃ (a b d q c r : Fin T → ℝ) (qT x0 M : ℝ),
      (∀ t, 0 < r t ∧ 0 ≤ q t ∧ 0 ≤ c t) ∧ 0 < qT ∧
      (∃ π, IsCausalAffine T π ∧ AchievesOn T a b d q c qT x0 M (BoxDist T r) π) ∧
      ¬ (∃ π, IsStatic T π ∧ AchievesOn T a b d q c qT x0 M (BoxDist T r) π)) ∧
  (∀ (T : ℕ) (a b d q c r : Fin T → ℝ) (qT x0 M : ℝ) (π : (Fin T → ℝ) → (Fin T → ℝ)),
    (∀ t, 0 ≤ r t ∧ 0 ≤ q t ∧ 0 ≤ c t) → 0 ≤ qT → IsCausalAffine T π →
    (AchievesOn T a b d q c qT x0 M (BoxDist T r) π ↔
      AchievesOn T a b d q c qT x0 M (BoxCorners T r) π))

end Challenge
