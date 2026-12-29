module

public import GiantVortex.RadialCoreCaccioppoli
public import GiantVortex.RadialGaussianMoments
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Integrating the existing whole-core Gaussian bound, including the origin. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore

theorem core_mass_le_gaussian_moment {n : ℕ} {β A c R L : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : RadialAdmissible n β U)
    (hA : 0 ≤ A) (hc : 0 < c) (hR : 0 ≤ R) (hL : 0 < L) (hLR : L ≤ R)
    (hgauss : ∀ u ∈ Ioc (0 : ℝ) (R - L),
      u * U.1 u ^ 2 ≤ A * R * Real.exp (-c * (R - u) ^ 2)) :
    (∫ u in Ioc (0 : ℝ) (R - L), u * U.1 u ^ 2) ≤
      A * R * (∫ t in Ici L, Real.exp (-c * t ^ 2)) := by
  have hcont : Continuous (fun u : ℝ => Real.exp (-c * (R - u) ^ 2)) := by fun_prop
  have hint := hcont.intervalIntegrable (μ := volume) (a := 0) (b := R - L)
  have hmono := setIntegral_mono_on (scalar_weighted_square_integrable hU)
    ((hint.1).const_mul (A * R)) measurableSet_Ioc hgauss
  have h0 : 0 ≤ R - L := sub_nonneg.mpr hLR
  have heq : (∫ u in Ioc (0 : ℝ) (R - L), A * R * Real.exp (-c * (R - u) ^ 2)) =
      A * R * (∫ t in L..R, Real.exp (-c * t ^ 2)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le h0,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => Real.exp (-c * t ^ 2)) R]
    simp only [sub_sub_cancel, sub_zero]
  rw [heq] at hmono
  have hm := gaussian_moment_interval_le 0 hc hL le_rfl hLR
  simp only [pow_zero, one_mul] at hm
  exact hmono.trans (mul_le_mul_of_nonneg_left hm (mul_nonneg hA hR))

end GiantVortex.RadialCore
end
