module

public import GiantVortex.RadialCoreEnergyAlgebra
public import GiantVortex.RadialMagneticLowerParabola
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-! The manuscript's interior potential estimate with one fixed cutoff fraction. -/

public section
open Set Filter Asymptotics MeasureTheory
open scoped Topology
namespace GiantVortex.RadialCore

theorem inner_potential_energy_bound_of_minimum {n : ℕ} {β R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 0 < R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    β / 16 * R ^ 2 ≤ (1 + β * R ^ 2 / (n : ℝ) ^ 2) * radialEnergy n β U := by
  let K := β * R ^ 2 / (n : ℝ) ^ 2
  let E := fun x : ℝ =>
    (n : ℝ) ^ 2 / (2 * x) * deriv U.2 x ^ 2 + x * deriv U.1 x ^ 2 +
    (n : ℝ) ^ 2 / x * U.2 x ^ 2 * U.1 x ^ 2 + β / 2 * x * (1 - U.1 x ^ 2) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpar := RadialMagnetic.lower_parabola_of_minimum hn hβ hU hmin hR hE
  have hbound : ∀ x ∈ Ioi (0 : ℝ),
      (Ioc 0 (R / 2)).indicator (fun y => β / 2 * y) x ≤ (1 + K) * E x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hM : 0 ≤ (n : ℝ) ^ 2 / (2 * x) * deriv U.2 x ^ 2 := by positivity
    have hG : 0 ≤ x * deriv U.1 x ^ 2 := by positivity
    have hC : 0 ≤ (n : ℝ) ^ 2 / x * U.2 x ^ 2 * U.1 x ^ 2 := by positivity
    have hP : 0 ≤ β / 2 * x * (1 - U.1 x ^ 2) ^ 2 := by positivity
    by_cases hsmall : x ≤ R / 2
    · rw [indicator_of_mem (show x ∈ Ioc 0 (R / 2) from ⟨hx, hsmall⟩)]
      have ha : 1 - x ^ 2 / R ^ 2 ≤ U.2 x := (le_max_left _ _).trans (hpar x hx)
      exact le_scaled_sum hM hG hC hP hK
        (potential_compensation hβ.le hnR hx (inner_coefficient_bound hR hx hsmall ha))
    · rw [indicator_of_notMem (show x ∉ Ioc 0 (R / 2) from fun h => hsmall h.2)]
      exact mul_nonneg (add_nonneg zero_le_one hK) (add_nonneg (add_nonneg (add_nonneg hM hG) hC) hP)
  have hi : IntegrableOn (fun x : ℝ => β / 2 * x) (Ioc 0 (R / 2)) :=
    ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint := integral_mono_ae (hi.integrable_indicator measurableSet_Ioc).integrableOn
    ((RadialVariation.admissible_energy_integrable hU).const_mul (1 + K))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hbound))
  have heq : (∫ x in Ioi (0 : ℝ), (Ioc 0 (R / 2)).indicator (fun y => β / 2 * y) x) =
      β / 16 * R ^ 2 := by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (half_pos hR).le,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [heq, integral_const_mul] at hint
  exact hint

end GiantVortex.RadialCore
end
