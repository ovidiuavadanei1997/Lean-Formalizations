module

public import GiantVortex.RadialPowerOriginBounds
public import GiantVortex.RadialScalarOriginBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Subcritical origin powers for every actual radial minimizer. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem scalar_origin_power_bound_of_minimum {n : ℕ} {β σ : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hσ : 1 ≤ σ) (hσn : σ < n)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∀ r ∈ Ioc 0 ρ,
      |U.1 r| ≤ (U.1 ρ / ρ ^ σ) * r ^ σ := by
  obtain ⟨hφ, _, hEq⟩ := RadialVariation.classical_equations_of_minimum (by omega) hU hmin
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  have hnonneg := hU.2.2.2.1
  let P : ℝ → ℝ := fun r => (n : ℝ) ^ 2 * U.2 r ^ 2 + β * r ^ 2 * (U.1 r ^ 2 - 1)
  have hP : Tendsto P (𝓝[>] 0) (𝓝 ((n : ℝ) ^ 2)) := by
    obtain ⟨_, _, _, _, hφlim, halim, _⟩ := hU
    have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [P, zero_pow (by decide : 2 ≠ 0), one_pow, mul_one, mul_zero, zero_mul,
      zero_sub, add_zero] using
      (tendsto_const_nhds.mul (halim.pow 2)).add
        ((tendsto_const_nhds.mul (hr.pow 2)).mul ((hφlim.pow 2).sub tendsto_const_nhds))
  have hmargin : σ ^ 2 < (n : ℝ) ^ 2 :=
    (sq_lt_sq₀ (zero_le_one.trans hσ) (Nat.cast_nonneg n)).mpr hσn
  obtain ⟨δ, hδ, hnear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hP.eventually (Ioi_mem_nhds hmargin))
  have hEqP : ∀ r : ℝ, 0 < r →
      r ^ 2 * deriv (deriv U.1) r + r * deriv U.1 r = P r * U.1 r := by
    intro r hr
    have he := (hEq r hr).1
    dsimp only [P]
    field_simp [hr.ne'] at he ⊢
    nlinarith only [he]
  refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ?_⟩
  intro r hr
  rw [abs_of_nonneg (hnonneg r hr.1).1]
  exact normalized_power_bound_of_radial_equation hφ (lt_min hδ zero_lt_one) hσ
    (hnonneg _ (lt_min hδ zero_lt_one)).1 (fun x hx => hcap x hx.1)
    (fun x hx => (hnear ⟨hx.1, hx.2.trans (min_le_left _ _)⟩).le)
    (fun x hx => hEqP x hx.1) r hr

end GiantVortex.RadialOrigin
end
