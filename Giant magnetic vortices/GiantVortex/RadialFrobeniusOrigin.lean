module

public import GiantVortex.RadialFrobeniusBranch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Value and first-jet Frobenius limits at the singular radial endpoint. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFrobenius

theorem branch_div_rpow (n : ℕ) (a b u : ℝ) (hu : 0 < u) :
    branch n a b u / u ^ ((n : ℝ) + 1 / 2) = regularFactor n a b (u ^ 2) := by
  exact mul_div_cancel_left₀ _ (ne_of_gt (Real.rpow_pos_of_pos hu _))

theorem branch_deriv_div_rpow (n : ℕ) (a b u : ℝ) (hu : 0 < u) :
    deriv (branch n a b) u / u ^ (((n : ℝ) + 1 / 2) - 1) =
      ((n : ℝ) + 1 / 2) * regularFactor n a b (u ^ 2) +
        2 * u ^ 2 * deriv (regularFactor n a b) (u ^ 2) := by
  rw [show deriv (branch n a b) u =
      PowerSquaredComposition.firstJet ((n : ℝ) + 1 / 2) (regularFactor n a b) u from
    (PowerSquaredComposition.hasDerivAt_value hu.ne'
      (regularFactor_hasDerivAt n a b (u ^ 2)).differentiableAt).deriv]
  dsimp only [PowerSquaredComposition.firstJet]
  rw [Real.rpow_sub hu, Real.rpow_one]
  field_simp [hu.ne', ne_of_gt (Real.rpow_pos_of_pos hu ((n : ℝ) + 1 / 2))]

theorem regularFactor_sq_tendsto (n : ℕ) (a b : ℝ) :
    Tendsto (fun u : ℝ => regularFactor n a b (u ^ 2)) (𝓝 0) (𝓝 1) := by
  have hc := (regularFactor_contDiff n a b).continuous.comp (continuous_id.pow 2)
  simpa only [Function.comp_def, Pi.pow_apply, id_eq,
    zero_pow (by decide : (2 : ℕ) ≠ 0), regularFactor_zero] using
    (hc.continuousAt (x := 0)).tendsto

theorem branch_frobenius_limit (n : ℕ) (a b : ℝ) :
    Tendsto (fun u : ℝ => branch n a b u / u ^ ((n : ℝ) + 1 / 2))
      (𝓝[>] 0) (𝓝 1) := by
  apply ((regularFactor_sq_tendsto n a b).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (branch_div_rpow n a b u hu).symm

theorem branch_deriv_frobenius_limit (n : ℕ) (a b : ℝ) :
    Tendsto (fun u : ℝ => deriv (branch n a b) u / u ^ (((n : ℝ) + 1 / 2) - 1))
      (𝓝[>] 0) (𝓝 ((n : ℝ) + 1 / 2)) := by
  have hd : Tendsto (fun u : ℝ => deriv (regularFactor n a b) (u ^ 2))
      (𝓝 0) (𝓝 (deriv (regularFactor n a b) 0)) := by
    have hz : Tendsto (fun u : ℝ => u ^ 2) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (continuousAt_id (x := (0 : ℝ))).tendsto.pow 2
    exact (regularFactor_deriv_hasDerivAt n a b 0).continuousAt.tendsto.comp hz
  have he : Tendsto (fun u : ℝ =>
      ((n : ℝ) + 1 / 2) * regularFactor n a b (u ^ 2) +
        2 * u ^ 2 * deriv (regularFactor n a b) (u ^ 2))
      (𝓝 0) (𝓝 ((n : ℝ) + 1 / 2)) := by
    simpa only [id_eq, mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero] using
      ((regularFactor_sq_tendsto n a b).const_mul ((n : ℝ) + 1 / 2)).add
        (((tendsto_id.pow 2).const_mul 2).mul hd)
  apply (he.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (branch_deriv_div_rpow n a b u hu).symm

theorem branch_eventually_pos (n : ℕ) (a b : ℝ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < branch n a b u ∧ 0 < deriv (branch n a b) u := by
  have hv := (branch_frobenius_limit n a b).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hd := (branch_deriv_frobenius_limit n a b).eventually
    (lt_mem_nhds (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2))
  filter_upwards [self_mem_nhdsWithin, hv, hd] with u hu hvu hdu
  exact ⟨(div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hu _)).mp hvu,
    (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hu _)).mp hdu⟩

end GiantVortex.RadialFrobenius
end
