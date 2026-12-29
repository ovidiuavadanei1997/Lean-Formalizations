module

public import GiantVortex.RadialLinearBarrier
public import GiantVortex.RadialScalarCapBound
public import GiantVortex.RadialMinimizerRegularity
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Linear decay at the origin for actual minimizers with degree at least two.
This is the part of the regular-singular argument needed for the magnetic
radius; it does not assert the complete scalar Frobenius expansion. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem scalar_linear_bound_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ ρ > 0, ∀ x ∈ Ioc 0 ρ, U.1 x ≤ ρ⁻¹ * x := by
  obtain ⟨hφ, _, hEq⟩ := RadialVariation.classical_equations_of_minimum (by omega) hU hmin
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  obtain ⟨_, _, _, _, hφ0, ha0, _⟩ := hU
  let P : ℝ → ℝ := fun r => (n : ℝ) ^ 2 * U.2 r ^ 2 + β * r ^ 2 * (U.1 r ^ 2 - 1)
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hP : Tendsto P (𝓝[>] 0) (𝓝 ((n : ℝ) ^ 2)) := by
    simpa only [P, zero_pow (by decide : 2 ≠ 0), one_pow, mul_one, mul_zero, zero_mul,
      zero_sub, add_zero] using
      (tendsto_const_nhds.mul (ha0.pow 2)).add
        ((tendsto_const_nhds.mul (hr.pow 2)).mul ((hφ0.pow 2).sub tendsto_const_nhds))
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnP : (1 : ℝ) < (n : ℝ) ^ 2 := by nlinarith only [hnR]
  obtain ⟨ρ, hρ, hnear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hP.eventually (Ioi_mem_nhds hnP))
  refine ⟨ρ, hρ, linear_bound_of_radial_equation hφ hρ
    (fun x hx => hcap x hx.1) (fun x hx => (hnear hx).le) ?_⟩
  intro x hx
  have he := (hEq x hx.1).1
  dsimp [P]
  field_simp [hx.1.ne'] at he ⊢
  nlinarith only [he]

end GiantVortex.RadialOrigin
end
