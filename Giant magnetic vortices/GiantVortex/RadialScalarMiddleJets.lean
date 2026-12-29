module

public import GiantVortex.RadialMinimizerPowerJets
public import GiantVortex.ScalarMiddleJetEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The exact radial scalar equation supplies the middle-region second-jet estimate. -/

public section
namespace GiantVortex.RadialOrigin

theorem scalar_middle_jets_of_minimum {n : ℕ} {β r η E G : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hr : 1 ≤ r) (hη : 0 ≤ η) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hfirst : U.1 r + |deriv U.1 r| / (1 + η) ≤ E)
    (hmag : |(n : ℝ) / r * U.2 r| ≤ G * (1 + η)) :
    |(1 + η ^ 2) * U.1 r| ≤ (1 + η) ^ 2 * E ∧
      |deriv (deriv U.1) r| ≤ (G ^ 2 + 5) * (1 + η) ^ 2 * E := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  refine scalar_middle_jet_envelope hr (hU.2.2.2.1 r hr0).1
    (RadialCap.scalar_le_one_of_minimum hβ hU hmin r hr0) hβ.le hβ4 hη hE hG ?_ hfirst hmag
  have he := ((RadialVariation.classical_equations_of_minimum (by omega) hU hmin).2.2 r hr0).1
  field_simp [hr0.ne'] at he ⊢
  exact he

end GiantVortex.RadialOrigin
end
