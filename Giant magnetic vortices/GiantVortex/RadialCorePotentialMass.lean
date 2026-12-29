module

public import GiantVortex.RadialCoreCaccioppoli
public import GiantVortex.ReducedRadialDensityBounds
import GiantVortex.RadialScalarCapBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! The core potential differs from its constant bulk density by the scalar mass. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore

theorem core_potential_background_bounds {n : ℕ} {β r : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hr : 0 < r) :
    β * r ^ 2 / 4 - β * (∫ u in Ioc (0 : ℝ) r, u * U.1 u ^ 2) ≤
      (∫ u in Ioc (0 : ℝ) r, β / 2 * u * (1 - U.1 u ^ 2) ^ 2) ∧
    (∫ u in Ioc (0 : ℝ) r, β / 2 * u * (1 - U.1 u ^ 2) ^ 2) ≤ β * r ^ 2 / 4 := by
  have hUcopy := hU
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hP⟩ := hUcopy
  have hPi := hP.mono_set (show Ioc (0 : ℝ) r ⊆ Ioi 0 from fun _ hu => hu.1)
  have hBi : IntegrableOn (fun u : ℝ => β / 2 * u) (Ioc 0 r) :=
    ((show Continuous (fun u : ℝ => β / 2 * u) by fun_prop).intervalIntegrable (μ := volume) 0 r).1
  have hMi := scalar_weighted_square_integrable (r := r) hU
  have hB : (∫ u : ℝ in Ioc 0 r, β / 2 * u) = β * r ^ 2 / 4 := by
    rw [← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const_mul,
      integral_id]
    ring
  have hpoint : ∀ u ∈ Ioc (0 : ℝ) r,
      β / 2 * u - β * (u * U.1 u ^ 2) ≤ β / 2 * u * (1 - U.1 u ^ 2) ^ 2 ∧
      β / 2 * u * (1 - U.1 u ^ 2) ^ 2 ≤ β / 2 * u := by
    intro u hu
    have hp := RadialDensity.potential_background_bounds hβ.le (hU.2.2.2.1 u hu.1).1
      (RadialCap.scalar_le_one_of_minimum hβ hU hmin u hu.1)
    have hlo := mul_le_mul_of_nonneg_right hp.1 hu.1.le
    have hhi := mul_le_mul_of_nonneg_right hp.2 hu.1.le
    constructor <;> nlinarith only [hlo, hhi]
  have hlo := setIntegral_mono_on (hBi.sub (hMi.const_mul β)) hPi measurableSet_Ioc
    (fun u hu => (hpoint u hu).1)
  have hhi := setIntegral_mono_on hPi hBi measurableSet_Ioc (fun u hu => (hpoint u hu).2)
  simp only [Pi.sub_apply] at hlo
  rw [integral_sub hBi (hMi.const_mul β), hB, integral_const_mul] at hlo
  rw [hB] at hhi
  exact ⟨hlo, hhi⟩

end GiantVortex.RadialCore
end
