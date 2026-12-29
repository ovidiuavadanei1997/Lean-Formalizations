module

public import GiantVortex.CoupledJostModeFixedPoint
public import GiantVortex.CoupledJostOperatorContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! Continuity of every actual normalized fixed-point family. The norm-two
and factor-four estimates are proved, not supplied; operator continuity is
derived from actual coefficient/rate data inside the family theorem. -/

public section

open Set Filter
open scoped BoundedContinuousFunction Topology

namespace GiantVortex.CoupledJostFixedPointContinuity

open CoupledJostModeFixedPoint

variable {A : Type*} [MetricSpace A] {Y : ℝ}

omit [MetricSpace A] in
/-- Every raw family of actual fixed points has the produced norm-two bound. -/
theorem norm_family_le_two (d : A → CoupledJostOperator.Data Y) (j : Fin 2)
    (F : A → (Ici Y →ᵇ (Fin 2 → ℝ)))
    (hL : ∀ a : A, ‖CoupledJostOperator.operator (d a)‖ ≤ (1 / 2 : ℝ))
    (hFix : ∀ a : A, F a = homogeneous Y j + CoupledJostOperator.operator (d a) (F a)) :
    ∀ a : A, ‖F a‖ ≤ 2 :=
  fun a => norm_fixedPoint_le_two (d a) j (hL a) (F a) (hFix a)

omit [MetricSpace A] in
/-- The exact residual is at the other actual fixed point. The shared
homogeneous term cancels, and its norm estimate is produced above. -/
theorem norm_sub_family_le_four (d : A → CoupledJostOperator.Data Y) (j : Fin 2)
    (F : A → (Ici Y →ᵇ (Fin 2 → ℝ)))
    (hL : ∀ a : A, ‖CoupledJostOperator.operator (d a)‖ ≤ (1 / 2 : ℝ))
    (hFix : ∀ a : A, F a = homogeneous Y j + CoupledJostOperator.operator (d a) (F a))
    (a b : A) :
    ‖F a - F b‖ ≤ 4 * ‖CoupledJostOperator.operator (d a) - CoupledJostOperator.operator (d b)‖ := by
  have h := LinearAffineFixedPoint.norm_sub_affine_fixedPoints_le
    (CoupledJostOperator.operator (d a)) (CoupledJostOperator.operator (d b))
    (homogeneous Y j) (homogeneous Y j) (F a) (F b) (hL a) (hFix a) (hFix b)
  have h' : ‖F a - F b‖ ≤ 2 *
      (‖CoupledJostOperator.operator (d a) - CoupledJostOperator.operator (d b)‖ * ‖F b‖) := by
    simpa only [sub_self, norm_zero, zero_add] using h
  calc
    ‖F a - F b‖ ≤ 2 *
        (‖CoupledJostOperator.operator (d a) - CoupledJostOperator.operator (d b)‖ * ‖F b‖) := h'
    _ ≤ 2 * (‖CoupledJostOperator.operator (d a) - CoupledJostOperator.operator (d b)‖ * 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_family_le_two d j F hL hFix b)
          (norm_nonneg (CoupledJostOperator.operator (d a) - CoupledJostOperator.operator (d b))))
        (by norm_num)
    _ = _ := by ring

/-- Actual common rates/coefficient continuity and actual smallness force
continuity of any family satisfying the raw normalized affine equations. -/
theorem continuous_family {σ M mStar : ℝ}
    (d : A → CoupledJostOperator.Data Y) (j : Fin 2)
    (F : A → (Ici Y →ᵇ (Fin 2 → ℝ)))
    (hL : ∀ a : A, ‖CoupledJostOperator.operator (d a)‖ ≤ (1 / 2 : ℝ))
    (hFix : ∀ a : A, F a = homogeneous Y j + CoupledJostOperator.operator (d a) (F a))
    (hσ : 0 < σ) (hM : 0 ≤ M) (hmStar : 0 < mStar)
    (hσd : ∀ a : A, (d a).σ = σ) (hMd : ∀ a : A, (d a).M = M)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hr : ∀ i : Fin 2, Continuous (fun a => (d a).r i))
    (hQ : ∀ i k : Fin 2, Continuous (fun z : A × Ici Y => (d z.1).Q i k z.2)) :
    Continuous F := by
  have hOp := CoupledJostOperatorContinuity.continuous_operator d
    hσ hM hmStar hσd hMd hmLower hm hr hQ
  apply continuous_iff_continuousAt.mpr
  intro b
  change Tendsto F (𝓝 b) (𝓝 (F b))
  apply (Metric.tendsto_nhds (u := F) (a := F b)).mpr
  intro ε hε
  have hT : Tendsto (fun a : A => CoupledJostOperator.operator (d a)) (𝓝 b)
      (𝓝 (CoupledJostOperator.operator (d b))) := hOp.continuousAt
  filter_upwards [(Metric.tendsto_nhds
    (u := fun a : A => CoupledJostOperator.operator (d a))
    (a := CoupledJostOperator.operator (d b))).mp hT (ε / 8) (by positivity)] with a ha
  rw [dist_eq_norm (CoupledJostOperator.operator (d a)) (CoupledJostOperator.operator (d b))] at ha
  rw [dist_eq_norm (F a) (F b)]
  have h := norm_sub_family_le_four d j F hL hFix a b
  linarith

/-- A jointly produced family remains existential, with raw uniqueness at
every parameter independent of continuity or reconstruction properties. -/
theorem exists_continuous_family {σ M mStar : ℝ}
    (d : A → CoupledJostOperator.Data Y) (j : Fin 2)
    (hL : ∀ a : A, ‖CoupledJostOperator.operator (d a)‖ ≤ (1 / 2 : ℝ))
    (hσ : 0 < σ) (hM : 0 ≤ M) (hmStar : 0 < mStar)
    (hσd : ∀ a : A, (d a).σ = σ) (hMd : ∀ a : A, (d a).M = M)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hr : ∀ i : Fin 2, Continuous (fun a => (d a).r i))
    (hQ : ∀ i k : Fin 2, Continuous (fun z : A × Ici Y => (d z.1).Q i k z.2)) :
    ∃ F : A → (Ici Y →ᵇ (Fin 2 → ℝ)),
      (∀ a : A, F a = homogeneous Y j + CoupledJostOperator.operator (d a) (F a)) ∧
      (∀ (a : A) (G : Ici Y →ᵇ (Fin 2 → ℝ)),
        G = homogeneous Y j + CoupledJostOperator.operator (d a) G → G = F a) ∧
      (∀ a : A, ‖F a‖ ≤ 2) ∧ Continuous F := by
  classical
  choose F hFix hUnique using fun a : A => existsUnique_normalized_fixedPoint (d a) j (hL a)
  exact ⟨F, hFix, hUnique, norm_family_le_two d j F hL hFix,
    continuous_family d j F hL hFix hσ hM hmStar hσd hMd hmLower hm hr hQ⟩

end GiantVortex.CoupledJostFixedPointContinuity

end
