module

public import GiantVortex.RadialQuadraticOriginBounds
public import GiantVortex.RadialScalarOriginBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Genuine scalar right derivative at the physical origin for actual minimizers. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem scalar_hasDerivWithinAt_zero_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 3 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hφ0 : U.1 0 = 0) :
    HasDerivWithinAt U.1 0 (Ici 0) 0 := by
  obtain ⟨hφ, _, hEq⟩ := RadialVariation.classical_equations_of_minimum (by omega) hU hmin
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  have hnonneg := hU.2.2.2.1
  obtain ⟨_, _, _, _, hφlim, halim, _⟩ := hU
  let P : ℝ → ℝ := fun r => (n : ℝ) ^ 2 * U.2 r ^ 2 + β * r ^ 2 * (U.1 r ^ 2 - 1)
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hP : Tendsto P (𝓝[>] 0) (𝓝 ((n : ℝ) ^ 2)) := by
    simpa only [P, zero_pow (by decide : 2 ≠ 0), one_pow, mul_one, mul_zero, zero_mul,
      zero_sub, add_zero] using
      (tendsto_const_nhds.mul (halim.pow 2)).add
        ((tendsto_const_nhds.mul (hr.pow 2)).mul ((hφlim.pow 2).sub tendsto_const_nhds))
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnP : (4 : ℝ) < (n : ℝ) ^ 2 := by nlinarith only [hnR]
  obtain ⟨ρ, hρ, hnear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hP.eventually (Ioi_mem_nhds hnP))
  apply hasDerivWithinAt_zero_of_radial_quadratic_comparison hφ hρ hφ0
    (fun x hx => ⟨(hnonneg x hx.1).1, hcap x hx.1⟩) (fun x hx => (hnear hx).le)
  intro x hx
  have he := (hEq x hx.1).1
  dsimp only [P]
  field_simp [hx.1.ne'] at he ⊢
  nlinarith only [he]

end GiantVortex.RadialOrigin
end
