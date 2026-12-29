module

public import GiantVortex.RadialMinimizerPowerJets
public import GiantVortex.ScalarAwayOriginCoefficient
public import GiantVortex.CoreScalarJetEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The actual scalar second derivative has only polynomial losses away from the origin. -/

public section
open Set
namespace GiantVortex.RadialOrigin

theorem scalar_second_bound_away_origin_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    {r : ℝ} (hr : 1 ≤ r) :
    |deriv (deriv U.1) r| ≤ |deriv U.1 r| + ((n : ℝ) ^ 2 + β) * U.1 r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hc := scalar_coefficient_abs_le_away_origin (N := (n : ℝ)) hr hβ.le
    (hU.2.2.2.1 r hr0).2
    ((RadialMagnetic.magnetic_monotonicity_of_minimum (by omega) hU hmin).2.2.2 r hr0)
    (hU.2.2.2.1 r hr0).1 (RadialCap.scalar_le_one_of_minimum hβ hU hmin r hr0)
  apply second_jet_abs_le_of_radial_equation hr (hU.2.2.2.1 r hr0).1 (hP := hc)
  have he := ((RadialVariation.classical_equations_of_minimum (by omega) hU hmin).2.2 r hr0).1
  field_simp [hr0.ne'] at he ⊢
  exact he

theorem scalar_away_origin_jets_of_core_envelope {n : ℕ} {β R r E : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hr : 1 ≤ r) (hrR : r ≤ R) (hE : 0 ≤ E)
    (hcore : U.1 r + |deriv U.1 r| / (1 + R - r) ≤ E) :
    |U.1 r| ≤ E ∧ |deriv U.1 r| ≤ (1 + R) * E ∧
      |deriv (deriv U.1) r| ≤ ((n : ℝ) ^ 2 + R + 5) * E := by
  have hf : 0 ≤ U.1 r := (hU.2.2.2.1 r (zero_lt_one.trans_le hr)).1
  have h := core_value_and_first_bounds hf hE (zero_le_one.trans hr) hrR hcore
  have hs := core_second_bound hf hE
    (add_nonneg (sq_nonneg (n : ℝ)) hβ.le) (zero_le_one.trans hr) hrR hcore
    (scalar_second_bound_away_origin_of_minimum hn hβ hU hmin hr)
  exact ⟨(abs_of_nonneg hf).trans_le h.1, h.2,
    hs.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hβ4] : 1 + R + ((n : ℝ) ^ 2 + β) ≤ (n : ℝ) ^ 2 + R + 5) hE)⟩

end GiantVortex.RadialOrigin
end
