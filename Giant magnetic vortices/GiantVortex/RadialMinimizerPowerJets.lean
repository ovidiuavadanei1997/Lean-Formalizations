module

public import GiantVortex.RadialMinimizerPowerOrigin
public import GiantVortex.RadialMinimizerZeroFlux
public import GiantVortex.RadialPowerEquationBounds
public import GiantVortex.RadialScalarCoefficientBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Origin powers for the actual value, first derivative and second derivative. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem scalar_origin_jet_bounds_of_minimum {n : ℕ} {β σ : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hσ : 1 ≤ σ) (hσn : σ < n)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∃ A ≥ 0, ∀ r ∈ Ioc 0 ρ,
      |U.1 r| ≤ A * r ^ σ ∧
      |deriv U.1 r| ≤ (((n : ℝ) ^ 2 + β) * A / σ) * r ^ (σ - 1) ∧
      |deriv (deriv U.1) r| ≤
        (((n : ℝ) ^ 2 + β) * A + ((n : ℝ) ^ 2 + β) * A / σ) * r ^ (σ - 2) := by
  obtain ⟨ρ, hρ, hρ1, hvalue⟩ := scalar_origin_power_bound_of_minimum hn hβ hσ hσn hU hmin
  obtain ⟨hφ, _, hEq⟩ := RadialVariation.classical_equations_of_minimum (by omega) hU hmin
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  have ha := (RadialMagnetic.magnetic_monotonicity_of_minimum (by omega) hU hmin).2.2.2
  have heq : ∀ r ∈ Ioc 0 ρ,
      r ^ 2 * deriv (deriv U.1) r + r * deriv U.1 r =
        ((n : ℝ) ^ 2 * U.2 r ^ 2 + β * r ^ 2 * (U.1 r ^ 2 - 1)) * U.1 r := by
    intro r hr
    have he := (hEq r hr.1).1
    field_simp [hr.1.ne'] at he ⊢
    nlinarith only [he]
  have hcoeff : ∀ r ∈ Ioc 0 ρ,
      |(n : ℝ) ^ 2 * U.2 r ^ 2 + β * r ^ 2 * (U.1 r ^ 2 - 1)| ≤ (n : ℝ) ^ 2 + β :=
    fun r hr => scalar_radial_coefficient_abs_le hβ.le hr.1.le (hr.2.trans hρ1)
      (hU.2.2.2.1 r hr.1).2 (ha r hr.1) (hU.2.2.2.1 r hr.1).1 (hcap r hr.1)
  have hjets := power_jets_of_radial_equation hφ (zero_lt_one.trans_le hσ)
    (add_nonneg (sq_nonneg (n : ℝ)) hβ.le)
    (scalar_flux_tendsto_zero_of_minimum hn hβ hU hmin) heq hcoeff hvalue
  exact ⟨ρ, hρ, hρ1, U.1 ρ / ρ ^ σ,
    div_nonneg (hU.2.2.2.1 ρ hρ).1 (Real.rpow_pos_of_pos hρ σ).le,
    fun r hr => ⟨hvalue r hr, hjets r hr⟩⟩

end GiantVortex.RadialOrigin
end
