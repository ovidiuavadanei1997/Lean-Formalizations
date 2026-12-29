module

public import GiantVortex.WeberGaussianMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform Gaussian consequences of the actual finite-mass solver estimates.
The two conditional solver estimates below are discharged by the already
constructed weighted-L1 Neumann solution, not added as source premises. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberGaussianMass

open WeberActualModelKernel

theorem mass_le_total {c Cq X x : ℝ} (hc : 0 < c) (hCq : 0 < Cq) (hX : 1 ≤ X)
    (q : C(Iic (-X), ℝ))
    (hq : ∀ t : Iic (-X), |q t| ≤ Cq * exp (-c * (t : ℝ) ^ 2))
    (hx : x ≤ -X) : mass q x ≤ mass q (-X) := by
  apply setIntegral_mono_set (weighted_gaussian_mass_bound hc hCq hX q hq le_rfl).1
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (abs_nonneg _)
  · exact ae_of_all _ (fun t ht => ht.trans hx)

theorem solver_gaussian_bounds {c Cq X : ℝ} (hc : 0 < c) (hCq : 0 < Cq) (hX : 1 ≤ X)
    (q : C(Iic (-X), ℝ))
    (hq : ∀ t : Iic (-X), |q t| ≤ Cq * exp (-c * (t : ℝ) ^ 2))
    (w : Iic (-X) →ᵇ ℝ)
    (hw : ∀ x : Iic (-X), |w x - 1| ≤ 16 * mass q x * exp (16 * mass q x))
    (hnorm : ‖w‖ ≤ exp (16 * mass q (-X))) :
    ‖w‖ ≤ exp (8 * Cq / c) ∧
      ∀ x : Iic (-X), |w x - 1| ≤
        ((8 * Cq / c) * exp (8 * Cq / c)) * exp (-c * (x : ℝ) ^ 2) / |(x : ℝ)| ^ 2 := by
  have htotal := total_mass_bound hc hCq hX q hq
  refine ⟨hnorm.trans (exp_le_exp.mpr htotal), ?_⟩
  intro x
  have hmass := (weighted_gaussian_mass_bound hc hCq hX q hq x.property).2
  have hH : 16 * mass q x ≤ 8 * Cq / c :=
    (mul_le_mul_of_nonneg_left (mass_le_total hc hCq hX q hq x.property) (by norm_num)).trans htotal
  calc
    |w x - 1| ≤ 16 * mass q x * exp (16 * mass q x) := hw x
    _ ≤ 16 * (Cq * exp (-c * (x : ℝ) ^ 2) / (2 * c * |(x : ℝ)| ^ 2)) * exp (8 * Cq / c) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmass (by norm_num)) (exp_le_exp.mpr hH)
        (exp_pos _).le (by positivity)
    _ = ((8 * Cq / c) * exp (8 * Cq / c)) * exp (-c * (x : ℝ) ^ 2) / |(x : ℝ)| ^ 2 := by ring

end GiantVortex.WeberGaussianMass

end
