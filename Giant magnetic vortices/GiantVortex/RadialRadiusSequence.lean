module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
import GiantVortex.RadialBoundedCouplingEnergy
import Mathlib.Tactic.Linarith

/-! The actual magnetic radius escapes every fixed window uniformly over a
bounded positive coupling family as the degree tends to infinity. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

theorem tendsto_magneticRadius_of_degrees
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (β : ℕ → ℝ) (hβ : ∀ j, 0 < β j) (B : ℝ) (hB : 0 ≤ B)
    (hβB : ∀ j, β j ≤ B) (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (β j) (U j))
    (hmin : ∀ j, ∀ V, RadialAdmissible (n j) (β j) V →
      radialEnergy (n j) (β j) (U j) ≤ radialEnergy (n j) (β j) V) :
    Tendsto (fun j => radialMagneticRadius (hn j) (hβ j) (hU j) (hmin j)) atTop atTop := by
  obtain ⟨c,hc,hlower⟩ := RadialTrial.exists_uniform_radius_lower_bound_le B hB
  apply tendsto_atTop.mpr
  intro T
  let S : ℝ := max 0 T
  have hS : 0 ≤ S := le_max_left _ _
  obtain ⟨N,hN⟩ := exists_nat_ge (S ^ 2 / c)
  filter_upwards [hninf.eventually (eventually_ge_atTop N)] with j hj
  let R := radialMagneticRadius (hn j) (hβ j) (hU j) (hmin j)
  have hR := (radialMagneticRadius_characterization (hn j) (hβ j) (hU j) (hmin j) R).mpr rfl
  have hscale := hlower (n j) (hn j) (β j) (hβ j) (hβB j) (U j) (hU j) (hmin j) R hR.1 hR.2
  have hlarge : S ^ 2 / c ≤ (n j : ℝ) := hN.trans (by exact_mod_cast hj)
  have hprod := (div_le_iff₀ hc).mp hlarge
  have hSR : S ≤ R := (sq_le_sq₀ hS hR.1.le).mp (by nlinarith only [hprod,hscale])
  exact (le_max_right _ _).trans hSR

end GiantVortex.RadialCore
end
