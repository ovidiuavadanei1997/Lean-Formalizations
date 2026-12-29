module

public import GiantVortex.RadialFrobeniusOrigin
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The vanishing branch and its first logarithmic correction at the regular singular endpoint. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFrobenius

theorem branch_tendsto_zero (n : ℕ) (a b : ℝ) :
    Tendsto (branch n a b) (𝓝[>] 0) (𝓝 0) := by
  change Tendsto (fun u : ℝ => u ^ ((n : ℝ) + 1 / 2) * regularFactor n a b (u ^ 2)) _ _
  have hp : 0 < (n : ℝ) + 1 / 2 := by positivity
  have hr : Tendsto (fun u : ℝ => u ^ ((n : ℝ) + 1 / 2)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using
      (Real.continuous_rpow_const hp.le).tendsto 0
  simpa only [zero_mul] using
    ((hr.mul (regularFactor_sq_tendsto n a b)).mono_left nhdsWithin_le_nhds)

theorem branch_log_deriv_correction (n : ℕ) (a b u : ℝ) (hu : 0 < u)
    (hf : regularFactor n a b (u ^ 2) ≠ 0) :
    (deriv (branch n a b) u / branch n a b u - ((n : ℝ) + 1 / 2) / u) / u =
      2 * deriv (regularFactor n a b) (u ^ 2) / regularFactor n a b (u ^ 2) := by
  have hd := branch_deriv_div_rpow n a b u hu
  rw [Real.rpow_sub hu, Real.rpow_one] at hd
  have hd' := (div_eq_iff (div_ne_zero
    (ne_of_gt (Real.rpow_pos_of_pos hu ((n : ℝ) + 1 / 2))) hu.ne')).mp hd
  rw [hd']
  dsimp only [branch, PowerSquaredComposition.value]
  field_simp [hu.ne', hf, ne_of_gt (Real.rpow_pos_of_pos hu ((n : ℝ) + 1 / 2))]
  ring

theorem regularFactor_deriv_sq_tendsto (n : ℕ) (a b : ℝ) :
    Tendsto (fun u : ℝ => deriv (regularFactor n a b) (u ^ 2))
      (𝓝 0) (𝓝 (a / ((n : ℝ) + 1))) := by
  have hz : Tendsto (fun u : ℝ => u ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (continuousAt_id (x := (0 : ℝ))).tendsto.pow 2
  simpa only [regularFactor_deriv_zero, Function.comp_def] using
    (regularFactor_deriv_hasDerivAt n a b 0).continuousAt.tendsto.comp hz

theorem branch_log_deriv_correction_limit (n : ℕ) (a b : ℝ) :
    Tendsto (fun u : ℝ =>
      (deriv (branch n a b) u / branch n a b u - ((n : ℝ) + 1 / 2) / u) / u)
      (𝓝[>] 0) (𝓝 (2 * a / ((n : ℝ) + 1))) := by
  have ht : Tendsto (fun u : ℝ =>
      2 * deriv (regularFactor n a b) (u ^ 2) / regularFactor n a b (u ^ 2))
      (𝓝 0) (𝓝 (2 * a / ((n : ℝ) + 1))) := by
    simpa only [Pi.div_def, div_one, mul_div_assoc] using
      ((regularFactor_deriv_sq_tendsto n a b).const_mul 2).div
        (regularFactor_sq_tendsto n a b) one_ne_zero
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < regularFactor n a b (u ^ 2) :=
    ((regularFactor_sq_tendsto n a b).mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hpos] with u hu hf
  exact (branch_log_deriv_correction n a b u hu hf.ne').symm

theorem branch_log_deriv_correction_isBigO (n : ℕ) (a b : ℝ) :
    (fun u : ℝ => deriv (branch n a b) u / branch n a b u - ((n : ℝ) + 1 / 2) / u)
      =O[𝓝[>] 0] (fun u => u) := by
  apply Asymptotics.isBigO_of_div_tendsto_nhds
    (l := 𝓝[>] (0 : ℝ)) ?_ (2 * a / ((n : ℝ) + 1))
      (branch_log_deriv_correction_limit n a b)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact fun h => (hu.ne' h).elim

end GiantVortex.RadialFrobenius
end
