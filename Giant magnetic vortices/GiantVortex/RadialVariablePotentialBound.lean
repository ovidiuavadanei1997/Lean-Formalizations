module

public import GiantVortex.RadialVariableCutoff
public import GiantVortex.RadialMagneticLowerParabola
public import GiantVortex.RadialMagneticEnergyIdentity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Variable-cutoff potential compensation combined with the exact magnetic identity. -/

public section
open Set Filter Asymptotics MeasureTheory
open scoped Topology
namespace GiantVortex.RadialCore

theorem variable_potential_energy_bound_of_minimum {n : ℕ} {β R L : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 0 < R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (hL : 2 ≤ L) :
    (n : ℝ) ^ 2 / R ^ 2 + β / 4 * ((1 - 1 / L) * R) ^ 2 ≤
      (1 + β * (L * R) ^ 2 / (n : ℝ) ^ 2) * radialEnergy n β U := by
  let K := β * (L * R) ^ 2 / (n : ℝ) ^ 2
  let M := fun x : ℝ => (n : ℝ) ^ 2 / (2 * x) * deriv U.2 x ^ 2 +
    (n : ℝ) ^ 2 / x * U.2 x ^ 2 * U.1 x ^ 2
  let E := fun x : ℝ =>
    (n : ℝ) ^ 2 / (2 * x) * deriv U.2 x ^ 2 + x * deriv U.1 x ^ 2 +
    (n : ℝ) ^ 2 / x * U.2 x ^ 2 * U.1 x ^ 2 + β / 2 * x * (1 - U.1 x ^ 2) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hθ : 0 < 1 - 1 / L := by
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hL
    linarith only [hi]
  have hpar := RadialMagnetic.lower_parabola_of_minimum hn hβ hU hmin hR hE
  have hid := RadialMagnetic.magnetic_coupling_identity_of_minimum hn hβ hU hmin hR hE
  have hbound : ∀ x ∈ Ioi (0 : ℝ),
      M x + (Ioc 0 ((1 - 1 / L) * R)).indicator (fun y => β / 2 * y) x ≤
        (1 + K) * E x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hM : 0 ≤ (n : ℝ) ^ 2 / (2 * x) * deriv U.2 x ^ 2 := by positivity
    have hG : 0 ≤ x * deriv U.1 x ^ 2 := by positivity
    have hQ : 0 ≤ (n : ℝ) ^ 2 / x * U.2 x ^ 2 * U.1 x ^ 2 := by positivity
    have hP : 0 ≤ β / 2 * x * (1 - U.1 x ^ 2) ^ 2 := by positivity
    apply magnetic_add_le_scaled_sum hM hG hP hK
    by_cases hsmall : x ≤ (1 - 1 / L) * R
    · rw [indicator_of_mem (show x ∈ Ioc 0 ((1 - 1 / L) * R) from ⟨hx, hsmall⟩)]
      have ha : 1 - x ^ 2 / R ^ 2 ≤ U.2 x := (le_max_left _ _).trans (hpar x hx)
      exact potential_compensation hβ.le hnR hx (variable_cutoff_coefficient hR hx hL hsmall ha)
    · rw [indicator_of_notMem (show x ∉ Ioc 0 ((1 - 1 / L) * R) from fun h => hsmall h.2)]
      exact add_nonneg hP (mul_nonneg hK hQ)
  have hi : IntegrableOn (fun x : ℝ => β / 2 * x) (Ioc 0 ((1 - 1 / L) * R)) :=
    ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hindicator := (hi.integrable_indicator measurableSet_Ioc).integrableOn (s := Ioi (0 : ℝ))
  have htotal := RadialVariation.admissible_energy_integrable hU
  obtain ⟨_, _, _, _, _, _, _, _, hM, _, hQ, _⟩ := hU
  have hint := integral_mono_ae ((hM.add hQ).add hindicator)
    (htotal.const_mul (1 + K))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hbound))
  have heq : (∫ x in Ioi (0 : ℝ),
      (Ioc 0 ((1 - 1 / L) * R)).indicator (fun y => β / 2 * y) x) =
      β / 4 * ((1 - 1 / L) * R) ^ 2 := by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (mul_pos hθ hR).le,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  simp only [Pi.add_apply] at hint
  have hmi : IntegrableOn M (Ioi (0 : ℝ)) volume := hM.add hQ
  have hadd := integral_add hmi hindicator
  simp only [M] at hadd
  rw [hadd, hid, heq, integral_const_mul] at hint
  exact hint

end GiantVortex.RadialCore
end
