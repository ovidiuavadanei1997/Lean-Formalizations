module

public import GiantVortex.RadialMagneticExpansion
public import GiantVortex.QuadraticExpansionUniqueness
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unique positive radius with the manuscript's full magnetic expansion.
The degree restriction suffices for the eventual boundary residual theorem. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialMagnetic

theorem positive_radius_unique {a : ℝ → ℝ} {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hER : (fun r => a r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (hES : (fun r => a r - (1 - r ^ 2 / S ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    R = S := by
  have hR' : (fun r => a r - (1 + (-(R ^ 2)⁻¹) * r ^ 2)) =O[𝓝[>] 0]
      (fun r : ℝ => r ^ 4) := by
    convert hER using 1
    funext r
    ring
  have hS' : (fun r => a r - (1 + (-(S ^ 2)⁻¹) * r ^ 2)) =O[𝓝[>] 0]
      (fun r : ℝ => r ^ 4) := by
    convert hES using 1
    funext r
    ring
  have hsq : R ^ 2 = S ^ 2 := inv_injective (neg_injective
    (RadialOrigin.quadratic_coefficient_unique hR' hS'))
  exact (sq_eq_sq₀ hR.le hS.le).mp hsq

theorem exists_positive_radius_of_negative_coefficient {a : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (hE : (fun r => a r - (1 + c / 2 * r ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    ∃ R : ℝ, 0 < R ∧ c = -2 / R ^ 2 ∧
      (fun r => a r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) := by
  have hp : 0 < -2 / c := div_pos_of_neg_of_neg (by norm_num) hc
  let R := Real.sqrt (-2 / c)
  have hR : 0 < R := Real.sqrt_pos.mpr hp
  have hsq : R ^ 2 = -2 / c := Real.sq_sqrt hp.le
  have he : c = -2 / R ^ 2 := by rw [hsq]; field_simp
  refine ⟨R, hR, he, ?_⟩
  convert hE using 1
  funext r
  rw [he]
  ring

theorem exists_unique_positive_radius_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃! R : ℝ, 0 < R ∧
      (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) := by
  obtain ⟨c, hc, _, hE⟩ := quartic_expansion_of_minimum hn hβ hU hmin
  obtain ⟨R, hR, _, hER⟩ := exists_positive_radius_of_negative_coefficient hc hE
  exact ⟨R, ⟨hR, hER⟩, fun S hS => positive_radius_unique hS.1 hR hS.2 hER⟩

theorem weighted_deriv_limit_of_radius {n : ℕ} {β R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 0 < R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    Tendsto (fun r : ℝ => r⁻¹ * deriv U.2 r) (𝓝[>] 0) (𝓝 (-2 / R ^ 2)) := by
  obtain ⟨c, hc, hlim, hEc⟩ := quartic_expansion_of_minimum hn hβ hU hmin
  obtain ⟨S, hS, hcs, hES⟩ := exists_positive_radius_of_negative_coefficient hc hEc
  have he : S = R := positive_radius_unique hS hR hES hE
  simpa only [hcs, he] using hlim

end GiantVortex.RadialMagnetic
end
