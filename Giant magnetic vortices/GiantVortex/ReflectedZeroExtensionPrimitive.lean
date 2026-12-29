module

public import GiantVortex.PositiveZeroExtensionPrimitive

/-! The primitive identity for reflection followed by scalar zero extension. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.IntervalCalculus

theorem integral_reflected_zero_extension_deriv {f d : ℝ → ℝ} {R η : ℝ}
    (hR : 0 < R) (hη : 0 ≤ η)
    (hd : ∀ x ∈ Ioc 0 R, HasDerivAt f (d x) x)
    (hi : IntegrableOn d (Ioc 0 R)) (hzero : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    (∫ x in (0 : ℝ)..η, if x < R then -d (R - x) else 0) =
      (if η < R then f (R - η) else 0) - f R := by
  have hg := hi.integrable_indicator measurableSet_Ioc
  have he : (∫ x in (0 : ℝ)..η, if x < R then -d (R - x) else 0) =
      ∫ x in (0 : ℝ)..η, -((Ioc 0 R).indicator d (R - x)) :=
    intervalIntegral.integral_congr_Ioo_of_le hη (fun x hx => by
      simp +contextual [indicator, sub_pos, hx.1.le, apply_ite])
  rw [he, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left,
    sub_zero, ← intervalIntegral.integral_symm,
    ← intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable (a := 0) (b := R - η))
      (hg.intervalIntegrable (a := 0) (b := R))]
  simp only [integral_indicator_deriv_from_zero (sub_le_self R hη) hd hi hzero,
    integral_indicator_deriv_from_zero le_rfl hd hi hzero, ite_eq_left hR, sub_pos]

end GiantVortex.IntervalCalculus
end
