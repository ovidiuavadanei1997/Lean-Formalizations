module

public import GiantVortex.RadialCorePotentialMass
import GiantVortex.RadialScalarCapBound
import Mathlib.Tactic.Linarith

/-! The tested scalar equation controls the reduced density error in the core. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore

theorem core_reduced_density_error_le {n : ℕ} {β r D M : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hr : 0 < r) (hD : 0 ≤ D) (hd : deriv U.1 r ≤ D)
    (hm : (∫ u in Ioc (0 : ℝ) r, u * U.1 u ^ 2) ≤ M) :
    |(∫ u in Ioc (0 : ℝ) r, (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 +
      β / 2 * u * (1 - U.1 u ^ 2) ^ 2) - β * r ^ 2 / 4| ≤ r * D + β * M := by
  have hUcopy := hU
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hC, hP⟩ := hUcopy
  have hsub : Ioc (0 : ℝ) r ⊆ Ioi 0 := fun _ hu => hu.1
  rw [integral_add (hC.mono_set hsub) (hP.mono_set hsub)]
  have hpot := core_potential_background_bounds hβ hU hmin hr
  have hcoup := core_coupling_integral_le_of_minimum hn hβ hU hmin hr
  have hφ0 := (hU.2.2.2.1 r hr).1
  have hφ1 := RadialCap.scalar_le_one_of_minimum hβ hU hmin r hr
  have hboundary : r * U.1 r * deriv U.1 r ≤ r * D := by
    have hh := (mul_le_mul_of_nonneg_left hd hφ0).trans (mul_le_of_le_one_left hD hφ1)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hr.le
  have hc0 : 0 ≤ ∫ u in Ioc (0 : ℝ) r, (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hu.1.le) (sq_nonneg _)) (sq_nonneg _)
  have hmβ := mul_le_mul_of_nonneg_left hm hβ.le
  have hrD : 0 ≤ r * D := mul_nonneg hr.le hD
  exact abs_le.mpr ⟨by linarith only [hpot.1, hc0, hmβ, hrD],
    by linarith only [hcoup, hpot.2, hmβ, hboundary]⟩

end GiantVortex.RadialCore
end
