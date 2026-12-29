module

public import GiantVortex.HalfLineNonlinearResponse
public import GiantVortex.IntervalWeightedNormAlgebra

/-! Zero forcing and the triangle-inequality step in the manuscript's
invariant-ball estimate. Analytic bounds are supplied by the actual assembly. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft

theorem halfLine_zero_response {K : ℝ} {w dw : C(Ici K, ℝ)}
    (β : ℝ) (G : C(Ici K, ℝ)) (d ell : ℝ → ℝ) (x : Ici K) :
    let E := HalfLineC1.Jet K w dw
    HalfLineC1.value (0 : E) x = ScalarHalfLine.response d ell
      (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value (0:E)) (HalfLineC1.value (0:E)))) K x ∧
    HalfLineC1.value (0 : E) x = ∫ s in Ici (x : ℝ), (s-x)*
      HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value (0:E)) (HalfLineC1.value (0:E))) s := by
  simp only [HalfLineC1.value_zero, scalarSourceMap_zero, magneticSourceMap_zero,
    ScalarHalfLine.response, HalfLineC1.extend, ContinuousMap.comp_apply, ContinuousMap.coe_zero,
    Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, integral_zero, sub_zero, and_self]

theorem sum_ball_bound {E : Type*} [Add E] (X : E → ℝ)
    (hadd : ∀ a b, X (a+b) ≤ X a+X b) {v a b : E} {r : ℝ}
    (hr : 0 ≤ r) (hv : X v ≤ r/3) (hab : X a+X b ≤ r/3) :
    X (v+a)+X b ≤ r := by
  linarith only [hadd v a, hr, hv, hab]

theorem halfLine_norm_smul {K : ℝ} {w dw : C(Ici K, ℝ)}
    (C : ℝ) (z : HalfLineC1.Jet K w dw) : ‖C • z‖ = |C| * ‖z‖ := by
  change ‖C • z.val‖ = |C| * ‖z.val‖
  simpa only [Real.norm_eq_abs] using norm_smul C z.val

theorem interval_jetNorm_zero {K T : ℝ} (w dw : C(Icc K T, ℝ))
    (hw : ∀ x, w x ≠ 0) (hdw : ∀ x, dw x ≠ 0) :
    IntervalC1.jetNorm w dw hw hdw (0 : IntervalC1.Jet K T) = 0 := by
  simpa only [zero_smul, abs_zero, zero_mul] using
    IntervalC1.jetNorm_smul w dw hw hdw 0 (0 : IntervalC1.Jet K T)

end GiantVortex.NonlinearLeft
end
