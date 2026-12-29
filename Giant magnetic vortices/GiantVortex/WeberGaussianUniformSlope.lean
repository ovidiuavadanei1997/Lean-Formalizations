module

public import GiantVortex.WeberGaussianSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform literal slope coefficient and produced eventual Gaussian cutoff. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberGaussianMass

open WeberActualModelKernel

theorem eventually_abs_le_mul_square_atBot (p : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atBot, |p| ≤ b * x ^ 2 := by
  filter_upwards [eventually_le_atBot (-max 1 (|p| / b))] with x hx
  have hr : max 1 (|p| / b) ≤ -x := by linarith only [hx]
  have hrone : 1 ≤ -x := (le_max_left _ _).trans hr
  have hrpos : 0 ≤ -x := zero_le_one.trans hrone
  have habs : |p| ≤ b * (-x) := by
    simpa only [mul_comm] using (div_le_iff₀ hb).1 ((le_max_right _ _).trans hr)
  have hrsq : -x ≤ x ^ 2 := by
    calc
      -x = (-x) * 1 := (mul_one _).symm
      _ ≤ (-x) * (-x) := mul_le_mul_of_nonneg_left hrone hrpos
      _ = x ^ 2 := by ring
  exact habs.trans (mul_le_mul_of_nonneg_left hrsq hb.le)

theorem eventual_first_slope_gaussian_uniform {ν κ X c Cq : ℝ}
    (hc : 0 < c) (hCq : 0 < Cq) (hκone : 1 ≤ κ) (hX : κ ≤ X)
    (D : C(Iic (-κ), ℝ))
    (hD : ∀ y : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y ≤ D y ∧
      0 < D y ∧ D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y)
    (q : C(Iic (-X), ℝ))
    (hq : ∀ t : Iic (-X), |q t| ≤ Cq * exp (-c * (t : ℝ) ^ 2))
    (f : Iic (-X) →ᵇ ℝ) (hnorm : ‖f‖ ≤ exp (8 * Cq / c)) :
    ∀ᶠ x : Iic (-X) in comap (fun x : Iic (-X) => (x : ℝ)) atBot,
      |(clamp D x ^ 2)⁻¹ *
        ∫ t : ℝ in Iic (x : ℝ), clamp D t ^ 2 * clamp q t * extendBCF f t| ≤
        ((81 / 25 : ℝ) * Cq * exp (8 * Cq / c) / (c + 1 / 2)) *
          exp (-c * (x : ℝ) ^ 2) / |(x : ℝ)| := by
  have hb : 0 < c + 1 / 2 := by linarith only [hc]
  filter_upwards [tendsto_comap.eventually (eventually_abs_le_mul_square_atBot (ν - 2) hb)] with x hx
  refine (first_slope_gaussian_bound hc hCq hκone hX D hD q hq f x.property hx).trans ?_
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply div_le_div_of_nonneg_right _ hb.le
  exact mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by norm_num) hCq.le)

end GiantVortex.WeberGaussianMass

end
