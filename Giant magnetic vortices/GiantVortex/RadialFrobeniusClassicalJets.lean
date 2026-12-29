module

public import GiantVortex.RadialFrobeniusAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Classical jets and the sublinear origin trace needed for unrestricted uniqueness. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFrobenius

theorem branch_hasDerivAt (n : ℕ) (a b : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (branch n a b) (deriv (branch n a b) u) u :=
  (PowerSquaredComposition.hasDerivAt_value hu.ne'
    (regularFactor_hasDerivAt n a b (u ^ 2)).differentiableAt).differentiableAt.hasDerivAt

theorem branch_deriv_hasDerivAt (n : ℕ) (a b : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (branch n a b))
      ((((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 + 4 * a + 4 * b * u ^ 2) * branch n a b u) u :=
  ((((branch_contDiffOn n a b).deriv_of_isOpen isOpen_Ioi (m := 1)
    (by exact le_top)).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds hu)).hasDerivAt).congr_deriv (branch_equation n a b u hu)

theorem branch_div_radius_tendsto_zero (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) :
    Tendsto (fun u : ℝ => branch n a b u / u) (𝓝[>] 0) (𝓝 0) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) + 1 / 2 - 1 := by linarith only [hn']
  have hr : Tendsto (fun u : ℝ => u ^ ((n : ℝ) + 1 / 2 - 1)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using (Real.continuous_rpow_const hp.le).tendsto 0
  have ht : Tendsto (fun u : ℝ =>
      u ^ ((n : ℝ) + 1 / 2 - 1) * regularFactor n a b (u ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      ((hr.mul (regularFactor_sq_tendsto n a b)).mono_left nhdsWithin_le_nhds)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  dsimp only [branch, PowerSquaredComposition.value]
  rw [Real.rpow_sub hu, Real.rpow_one, div_mul_eq_mul_div]

theorem potential_continuousOn (n : ℕ) (a b : ℝ) :
    ContinuousOn (fun u : ℝ => ((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 + 4 * a + 4 * b * u ^ 2)
      (Ioi 0) :=
  ((continuousOn_const.div (continuousOn_id.pow 2) (fun _ hu => pow_ne_zero 2 hu.ne')).add
    continuousOn_const).add (continuousOn_const.mul (continuousOn_id.pow 2))

end GiantVortex.RadialFrobenius
end
