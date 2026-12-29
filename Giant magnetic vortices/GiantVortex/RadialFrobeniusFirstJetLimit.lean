module

public import GiantVortex.RadialFrobeniusClassicalJets
import Mathlib.Tactic.Linarith

/-! The actual first derivative of a regular radial branch vanishes at the origin. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFrobenius

theorem branch_deriv_tendsto_zero (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) :
    Tendsto (deriv (branch n a b)) (𝓝[>] 0) (𝓝 0) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < ((n : ℝ) + 1 / 2) - 1 := by linarith only [hn']
  have hr : Tendsto (fun u : ℝ => u ^ (((n : ℝ) + 1 / 2) - 1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using
      (((Real.continuous_rpow_const hp.le).tendsto 0).mono_left nhdsWithin_le_nhds)
  have ht : Tendsto (fun u : ℝ =>
      (deriv (branch n a b) u / u ^ (((n : ℝ) + 1 / 2) - 1)) *
        u ^ (((n : ℝ) + 1 / 2) - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (branch_deriv_frobenius_limit n a b).mul hr
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu _).ne'

end GiantVortex.RadialFrobenius
end
