module

public import GiantVortex.RadialMinimizerPowerJets
public import GiantVortex.RadialMagneticLowerParabola
public import GiantVortex.OriginDegreeExponent
public import GiantVortex.OriginScalarCoefficientLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Normalized degree-dependent powers on the unit physical core of actual minimizers. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem unit_origin_power_jets_of_minimum {n : ℕ} {β R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 6 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    let m : ℝ := (n / 3 : ℕ)
    ∀ r ∈ Ioc (0 : ℝ) 1,
      |U.1 r| ≤ U.1 1 * r ^ m ∧
      |deriv U.1 r| ≤ (((n : ℝ) ^ 2 + β) * U.1 1 / m) * r ^ (m - 1) ∧
      |deriv (deriv U.1) r| ≤
        (((n : ℝ) ^ 2 + β) * U.1 1 + ((n : ℝ) ^ 2 + β) * U.1 1 / m) * r ^ (m - 2) := by
  intro m
  obtain ⟨hm, _, hmN⟩ := degree_origin_exponent_bounds hn
  obtain ⟨hφ, _, hEq⟩ := RadialVariation.classical_equations_of_minimum (by omega) hU hmin
  have hpar := RadialMagnetic.lower_parabola_of_minimum (by omega) hβ hU hmin
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hR) hE
  have hP : ∀ r ∈ Ioc (0 : ℝ) 1, m ^ 2 ≤
      (n : ℝ) ^ 2 * U.2 r ^ 2 + β * r ^ 2 * (U.1 r ^ 2 - 1) :=
    fun r hr => scalar_radial_coefficient_ge_third_degree (by exact_mod_cast hn)
      ((by norm_num : (0 : ℝ) ≤ 2).trans hm) hmN hβ.le hβ4 hr.1.le hr.2
      (magnetic_half_le_of_lower_parabola hR hr.1.le hr.2
        ((le_max_left _ _).trans (hpar r hr.1)))
  have heq : ∀ r ∈ Ioc (0 : ℝ) 1,
      r ^ 2 * deriv (deriv U.1) r + r * deriv U.1 r =
        ((n : ℝ) ^ 2 * U.2 r ^ 2 + β * r ^ 2 * (U.1 r ^ 2 - 1)) * U.1 r := by
    intro r hr
    have he := (hEq r hr.1).1
    field_simp [hr.1.ne'] at he ⊢
    exact he
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  have hvalue : ∀ r ∈ Ioc (0 : ℝ) 1, |U.1 r| ≤ U.1 1 * r ^ m := fun r hr => by
    simpa only [Real.one_rpow, div_one, abs_of_nonneg (hU.2.2.2.1 r hr.1).1] using
      normalized_power_bound_of_radial_equation hφ zero_lt_one
        ((by norm_num : (1 : ℝ) ≤ 2).trans hm) (hU.2.2.2.1 1 zero_lt_one).1
        (fun r hr => hcap r hr.1) hP heq r hr
  have hcoeff : ∀ r ∈ Ioc (0 : ℝ) 1,
      |(n : ℝ) ^ 2 * U.2 r ^ 2 + β * r ^ 2 * (U.1 r ^ 2 - 1)| ≤ (n : ℝ) ^ 2 + β :=
    fun r hr => scalar_radial_coefficient_abs_le hβ.le hr.1.le hr.2
      (hU.2.2.2.1 r hr.1).2
      ((RadialMagnetic.magnetic_monotonicity_of_minimum (by omega) hU hmin).2.2.2 r hr.1)
      (hU.2.2.2.1 r hr.1).1 (hcap r hr.1)
  exact fun r hr => ⟨hvalue r hr, power_jets_of_radial_equation hφ
    ((by norm_num : (0 : ℝ) < 2).trans_le hm)
    (add_nonneg (sq_nonneg (n : ℝ)) hβ.le)
    (scalar_flux_tendsto_zero_of_minimum (by omega) hβ hU hmin) heq hcoeff hvalue r hr⟩

end GiantVortex.RadialOrigin
end
