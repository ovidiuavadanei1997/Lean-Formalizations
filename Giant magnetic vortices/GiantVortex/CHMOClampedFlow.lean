module

public import GiantVortex.CHMOIVP
public import GiantVortex.CHMOPolynomialBounds
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A literal bounded auxiliary CHMO field and its finite-time flow

Each state coordinate is clamped to [−R,R] before evaluating the actual CHMO
polynomial vector field. The resulting auxiliary field is globally bounded
and globally Lipschitz, with explicit constants proved from monomial bounds.
It agrees with the original field throughout the box. Picard–Lindelöf then
provides a jointly continuous flow on any prescribed finite time interval.

This is a truncated auxiliary equation. Removing the clamp along a trajectory
requires separate strip and state bounds; no global existence statement for
the original cubic CHMO equation is asserted here.
-/

public section

open Set Metric
open scoped NNReal Topology

namespace GiantVortex.CHMOClampedFlow

/-- Coordinatewise projection to the literal box [−R,R]. -/
@[expose] def clamp (R : ℝ≥0) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => max (-(R : ℝ)) (min (R : ℝ) (z i))

/-- The actual CHMO polynomial field evaluated at the clamped state. -/
@[expose] def clampedField (κ : ℝ) (R : ℝ≥0) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  CHMOIVP.vectorField κ (clamp R z)

/-- An explicit common constant for all four coordinate differences. -/
@[expose] noncomputable def lipschitzConstant (κ : ℝ) (R : ℝ≥0) : ℝ≥0 :=
  max 1 (max (‖κ‖₊ ^ 2 * (6 * R ^ 2 + 1)) (3 * R ^ 2))

/-- A global norm bound for the auxiliary field, using its value zero at zero. -/
@[expose] noncomputable def fieldBound (κ : ℝ) (R : ℝ≥0) : ℝ≥0 :=
  lipschitzConstant κ R * R

theorem clamp_mem_box (R : ℝ≥0) (z : Fin 4 → ℝ) (i : Fin 4) :
    clamp R z i ∈ Icc (-(R : ℝ)) (R : ℝ) := by
  exact ⟨le_max_left _ _, max_le (by linarith only [R.coe_nonneg]) (min_le_left _ _)⟩

theorem norm_clamp_le (R : ℝ≥0) (z : Fin 4 → ℝ) : ‖clamp R z‖ ≤ (R : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg R.coe_nonneg).mpr
  intro i
  simpa only [Real.norm_eq_abs] using abs_le.mpr (clamp_mem_box R z i)

theorem clamp_eq_self (R : ℝ≥0) (z : Fin 4 → ℝ)
    (hz : ∀ i, z i ∈ Icc (-(R : ℝ)) (R : ℝ)) : clamp R z = z := by
  funext i
  dsimp only [clamp]
  rw [min_eq_right (hz i).2, max_eq_right (hz i).1]

theorem clamp_eq_self_of_norm_le (R : ℝ≥0) (z : Fin 4 → ℝ)
    (hz : ‖z‖ ≤ (R : ℝ)) : clamp R z = z := by
  apply clamp_eq_self
  intro i
  exact abs_le.mp ((Real.norm_eq_abs (z i)) ▸ (norm_le_pi_norm z i).trans hz)

theorem lipschitzWith_clamp (R : ℝ≥0) : LipschitzWith 1 (clamp R) := by
  have hs : LipschitzWith 1 (fun x : ℝ => max (-(R : ℝ)) (min (R : ℝ) x)) :=
    (LipschitzWith.id.const_min (R : ℝ)).const_max (-(R : ℝ))
  apply LipschitzWith.mk_one
  intro x y
  simp only [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr
  intro i
  have hi : ‖clamp R x i - clamp R y i‖ ≤ ‖x i - y i‖ := by
    simpa only [clamp, dist_eq_norm, NNReal.coe_one, one_mul] using
      hs.dist_le_mul (x i) (y i)
  exact hi.trans (norm_le_pi_norm (x - y) i)

/-- The original polynomial field has the stated difference bound on the box.
Its cubic constants are proved by the actual monomial-difference estimates. -/
theorem vectorField_norm_sub_le (κ : ℝ) (R : ℝ≥0) (x y : Fin 4 → ℝ)
    (hx : ‖x‖ ≤ (R : ℝ)) (hy : ‖y‖ ≤ (R : ℝ)) :
    ‖CHMOIVP.vectorField κ x - CHMOIVP.vectorField κ y‖ ≤
      (lipschitzConstant κ R : ℝ) * ‖x - y‖ := by
  have hxi (i : Fin 4) : ‖x i‖ ≤ (R : ℝ) := (norm_le_pi_norm x i).trans hx
  have hyi (i : Fin 4) : ‖y i‖ ≤ (R : ℝ) := (norm_le_pi_norm y i).trans hy
  have hd (i : Fin 4) : ‖x i - y i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
  have hKone : (1 : ℝ) ≤ (lipschitzConstant κ R : ℝ) := by
    simp [lipschitzConstant]
  have hKscalar : ‖κ‖ ^ 2 * (6 * (R : ℝ) ^ 2 + 1) ≤
      (lipschitzConstant κ R : ℝ) := by
    simp [lipschitzConstant]
  have hKgauge : 3 * (R : ℝ) ^ 2 ≤ (lipschitzConstant κ R : ℝ) := by
    simp [lipschitzConstant]
  have hlinear (i : Fin 4) : ‖x i - y i‖ ≤ (lipschitzConstant κ R : ℝ) * ‖x - y‖ := by
    calc
      ‖x i - y i‖ ≤ ‖x - y‖ := hd i
      _ = 1 * ‖x - y‖ := (one_mul _).symm
      _ ≤ (lipschitzConstant κ R : ℝ) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hKone (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (lipschitzConstant κ R).coe_nonneg (norm_nonneg (x - y)))).mpr
  intro i
  fin_cases i
  · exact hlinear 1
  · change ‖κ ^ 2 * x 0 * (x 0 ^ 2 - 1 + x 2 ^ 2) -
        κ ^ 2 * y 0 * (y 0 ^ 2 - 1 + y 2 ^ 2)‖ ≤ _
    have hc := CHMOPolynomial.cube_difference_le (hxi 0) (hyi 0) (hd 0)
    have hm := CHMOPolynomial.mul_square_difference_le (hxi 0) (hxi 2) (hyi 2)
      (hd 0) (hd 2)
    have hsum : ‖(x 0 ^ 3 - y 0 ^ 3) - (x 0 - y 0) +
        (x 0 * x 2 ^ 2 - y 0 * y 2 ^ 2)‖ ≤ (6 * (R : ℝ) ^ 2 + 1) * ‖x - y‖ := by
      calc
        _ ≤ (3 * (R : ℝ) ^ 2 * ‖x - y‖ + ‖x - y‖) +
            3 * (R : ℝ) ^ 2 * ‖x - y‖ :=
          norm_add_le_of_le (norm_sub_le_of_le hc (hd 0)) hm
        _ = _ := by ring
    calc
      _ = ‖κ ^ 2 * ((x 0 ^ 3 - y 0 ^ 3) - (x 0 - y 0) +
          (x 0 * x 2 ^ 2 - y 0 * y 2 ^ 2))‖ := by congr 1; ring
      _ ≤ ‖κ‖ ^ 2 * ((6 * (R : ℝ) ^ 2 + 1) * ‖x - y‖) :=
        norm_mul_le_of_le (by rw [norm_pow]) hsum
      _ = (‖κ‖ ^ 2 * (6 * (R : ℝ) ^ 2 + 1)) * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKscalar (norm_nonneg _)
  · exact hlinear 3
  · change ‖x 0 ^ 2 * x 2 - y 0 ^ 2 * y 2‖ ≤ _
    exact (CHMOPolynomial.square_mul_difference_le (hxi 0) (hxi 2) (hyi 0)
      (hd 0) (hd 2)).trans (mul_le_mul_of_nonneg_right hKgauge (norm_nonneg _))

theorem lipschitzWith_clampedField (κ : ℝ) (R : ℝ≥0) :
    LipschitzWith (lipschitzConstant κ R) (clampedField κ R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm]
  have hc : ‖clamp R x - clamp R y‖ ≤ ‖x - y‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (lipschitzWith_clamp R).dist_le_mul x y
  exact (vectorField_norm_sub_le κ R (clamp R x) (clamp R y)
    (norm_clamp_le R x) (norm_clamp_le R y)).trans
      (mul_le_mul_of_nonneg_left hc (lipschitzConstant κ R).coe_nonneg)

theorem norm_clampedField_le (κ : ℝ) (R : ℝ≥0) (z : Fin 4 → ℝ) :
    ‖clampedField κ R z‖ ≤ (fieldBound κ R : ℝ) := by
  have hzero : CHMOIVP.vectorField κ (0 : Fin 4 → ℝ) = 0 := by
    funext i
    fin_cases i <;> simp [CHMOIVP.vectorField]
  have h := vectorField_norm_sub_le κ R (clamp R z) 0 (norm_clamp_le R z)
    (by simpa only [norm_zero] using R.coe_nonneg)
  rw [hzero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_clamp_le R z)
    (lipschitzConstant κ R).coe_nonneg)

theorem clampedField_eq_original (κ : ℝ) (R : ℝ≥0) (z : Fin 4 → ℝ)
    (hz : ∀ i, z i ∈ Icc (-(R : ℝ)) (R : ℝ)) :
    clampedField κ R z = CHMOIVP.vectorField κ z := by
  rw [clampedField, clamp_eq_self R z hz]

theorem clampedField_eq_original_of_norm_le (κ : ℝ) (R : ℝ≥0) (z : Fin 4 → ℝ)
    (hz : ‖z‖ ≤ (R : ℝ)) : clampedField κ R z = CHMOIVP.vectorField κ z := by
  rw [clampedField, clamp_eq_self_of_norm_le R z hz]

/-- Explicit Picard–Lindelöf parameters on an arbitrary finite symmetric
interval. The spatial radius is L*T+r, with no smallness condition on K*T. -/
theorem isPicardLindelof (κ : ℝ) (R T r : ℝ≥0) (x₀ : Fin 4 → ℝ) :
    IsPicardLindelof (fun _ => clampedField κ R)
      (⟨0, by constructor <;> linarith only [T.coe_nonneg]⟩ : Icc (-(T : ℝ)) (T : ℝ))
      x₀ (fieldBound κ R * T + r) r (fieldBound κ R) (lipschitzConstant κ R) := by
  apply IsPicardLindelof.of_time_independent
  · intro x hx
    exact norm_clampedField_le κ R x
  · exact (lipschitzWith_clampedField κ R).lipschitzOnWith
  · simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_add, NNReal.coe_mul]
    linarith

/-- A supplied bounded clamped field has an actual jointly continuous flow
for every finite symmetric time interval and every initial-state ball. Only
the clamped equation is asserted; the function is constrained on that domain. -/
theorem exists_finite_flow (κ : ℝ) (R T r : ℝ≥0) (x₀ : Fin 4 → ℝ) :
    ∃ α : (Fin 4 → ℝ) × ℝ → (Fin 4 → ℝ),
      (∀ x ∈ closedBall x₀ (r : ℝ), α (x, 0) = x ∧
        ∀ t ∈ Icc (-(T : ℝ)) (T : ℝ),
          HasDerivWithinAt (fun s => α (x, s)) (clampedField κ R (α (x, t)))
            (Icc (-(T : ℝ)) (T : ℝ)) t) ∧
      ContinuousOn α (closedBall x₀ (r : ℝ) ×ˢ Icc (-(T : ℝ)) (T : ℝ)) :=
  (isPicardLindelof κ R T r x₀).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn

end GiantVortex.CHMOClampedFlow

end
