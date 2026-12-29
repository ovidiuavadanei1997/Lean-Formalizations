module

public import GiantVortex.IntervalPotentialOperator
import Mathlib.Analysis.Normed.Operator.Mul

/-! Scalar multiplication of a square-integrable class by a continuous coefficient. -/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace GiantVortex.IntervalH2Analysis
variable {a b : ℝ}

/-- The literal product, bounded from the uniform norm times L² to L². -/
def scalarMultiply (hab : a < b) :
    C(Icc a b, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Icc a b)) :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict (Icc a b)) ∞ 2 2).comp
    (continuousToLp hab ∞)

theorem coeFn_scalarMultiply (hab : a < b) (f : C(Icc a b, ℝ))
    (g : Lp ℝ 2 (volume.restrict (Icc a b))) :
    scalarMultiply hab f g =ᵐ[volume.restrict (Icc a b)] fun x => extend hab f x * g x := by
  have h := ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℝ ℝ)
    (continuousToLp hab ∞ f) g
  exact h.trans ((coeFn_continuousToLp hab ∞ f).mono fun x hx => congrArg (· * g x) hx)

theorem norm_scalarMultiply_le (hab : a < b) (f : C(Icc a b, ℝ))
    (g : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ‖scalarMultiply hab f g‖ ≤ ‖f‖ * ‖g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_scalarMultiply hab f g] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _)

/-- Multiplication of weak-jet components has an interval-only bilinear bound. -/
theorem norm_scalarMultiply_representative_le (hab : a < b) (i : Fin 2) (j : Fin 3)
    (u v : IntervalH2 ℝ a b) :
    ‖scalarMultiply hab (representative hab i u) (component j v)‖ ≤
      traceConstant a b * ‖u‖ * ‖v‖ := by
  have hr : ‖representative hab i u‖ ≤ traceConstant a b * ‖u‖ :=
    (ContinuousMap.norm_le _ (mul_nonneg (traceConstant_nonneg hab) (norm_nonneg _))).mpr
      (norm_representative_apply_le hab i u)
  exact (norm_scalarMultiply_le hab _ _).trans
    (mul_le_mul hr (norm_component_le v j) (norm_nonneg _)
      (mul_nonneg (traceConstant_nonneg hab) (norm_nonneg _)))

end GiantVortex.IntervalH2Analysis
end
