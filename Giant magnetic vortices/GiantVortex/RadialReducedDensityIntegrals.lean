module

public import GiantVortex.ReducedRadialDensityBounds
public import GiantVortex.WeightedExponentialTail
public import GiantVortex.RadialScalarCapBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite bridge and exterior integrals in the reduced virial split. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialDensity

theorem bridge_integral_le {n : ℕ} {β r ρ D : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hr : 0 < r) (hrρ : r ≤ ρ)
    (hΓ : ∀ u ∈ Ioc r ρ, |(n : ℝ) / u * U.2 u| ≤ D) :
    (∫ u in Ioc r ρ, (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 +
      β / 2 * u * (1 - U.1 u ^ 2) ^ 2) ≤ (D ^ 2 + 2) * ρ * (ρ - r) := by
  have hUcopy := hU
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hC, hP⟩ := hUcopy
  have hint := (hC.add hP).mono_set (show Ioc r ρ ⊆ Ioi 0 from fun _ hu => hr.trans hu.1)
  change IntegrableOn (fun u : ℝ => (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 +
    β / 2 * u * (1 - U.1 u ^ 2) ^ 2) (Ioc r ρ) at hint
  have hconst : IntegrableOn (fun _ : ℝ => (D ^ 2 + 2) * ρ) (Ioc r ρ) :=
    (continuous_const.intervalIntegrable (μ := volume) r ρ).1
  have hh := setIntegral_mono_on hint hconst measurableSet_Ioc (fun u hu => ?_)
  · have heq : (∫ u : ℝ in Ioc r ρ, (D ^ 2 + 2) * ρ) = (D ^ 2 + 2) * ρ * (ρ - r) := by
      rw [← intervalIntegral.integral_of_le hrρ, intervalIntegral.integral_const]
      simp only [smul_eq_mul, mul_comm (ρ - r)]
    rw [heq] at hh
    exact hh
  · have hu0 : 0 < u := hr.trans hu.1
    have hp := reduced_density_bridge_bound hβ.le hβ4 (hU.2.2.2.1 u hu0).1
      (RadialCap.scalar_le_one_of_minimum hβ hU hmin u hu0) (hΓ u hu)
    have hid : (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 +
        β / 2 * u * (1 - U.1 u ^ 2) ^ 2 =
        u * (((n : ℝ) / u * U.2 u) ^ 2 * U.1 u ^ 2 + β / 2 * (1 - U.1 u ^ 2) ^ 2) := by
      field_simp
    rw [hid]
    exact (mul_le_mul_of_nonneg_left hp.2 hu0.le).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ D ^ 2 + 2))

theorem exterior_integral_le {n : ℕ} {β ρ C c : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hc : 0 < c)
    (hΓ : ∀ u ∈ Ioi ρ, (n : ℝ) / u * U.2 u ≤ C * Real.exp (-c * (u - ρ)))
    (hH : ∀ u ∈ Ioi ρ, 1 - U.1 u ≤ C * Real.exp (-c * (u - ρ))) :
    (∫ u in Ioi ρ, (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 +
      β / 2 * u * (1 - U.1 u ^ 2) ^ 2) ≤
      9 * C ^ 2 * (ρ / (2 * c) + 1 / (2 * c) ^ 2) := by
  have hUcopy := hU
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hCoupling, hP⟩ := hUcopy
  have hint := (hCoupling.add hP).mono_set (Ioi_subset_Ioi hρ.le)
  change IntegrableOn (fun u : ℝ => (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 +
    β / 2 * u * (1 - U.1 u ^ 2) ^ 2) (Ioi ρ) at hint
  have hc2 : 0 < 2 * c := mul_pos (by norm_num) hc
  have hi := (weighted_exponential_tail_integrable hc2 hρ.le).const_mul (9 * C ^ 2)
  have hh := setIntegral_mono_on hint hi measurableSet_Ioi (fun u hu => ?_)
  · rw [integral_const_mul, weighted_exponential_tail_integral hc2 hρ.le] at hh
    exact hh
  · have hu0 : 0 < u := hρ.trans hu
    have hp := reduced_density_exponential_bound hβ.le hβ4 (hU.2.2.2.1 u hu0).1
      (RadialCap.scalar_le_one_of_minimum hβ hU hmin u hu0)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg n) hu0.le) (hU.2.2.2.1 u hu0).2)
      hC (hΓ u hu) (hH u hu)
    have hid : (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 +
        β / 2 * u * (1 - U.1 u ^ 2) ^ 2 =
        u * (((n : ℝ) / u * U.2 u) ^ 2 * U.1 u ^ 2 + β / 2 * (1 - U.1 u ^ 2) ^ 2) := by
      field_simp
    rw [hid]
    convert mul_le_mul_of_nonneg_left hp hu0.le using 1
    ring

end GiantVortex.RadialDensity
end
