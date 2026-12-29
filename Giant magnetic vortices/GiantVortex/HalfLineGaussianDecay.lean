module

public import GiantVortex.MovingPowerGaussianAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Decay of the exact polynomial Gaussian weights used by the left chart. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.HalfLineGaussian

theorem tendsto_weight_zero {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (K : ℝ) :
    Tendsto (fun x : ℝ => (1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2))) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ =>
      (2 ^ p * Real.exp (c * K ^ 2)) * (x ^ p * Real.exp (-c * x ^ 2))) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, mul_zero] using
      (GaussianPolynomialAbsorption.tendsto_rpow_mul_exp_neg_rpow p hc
        (show (0 : ℝ) < 2 by norm_num)).const_mul (2 ^ p * Real.exp (c * K ^ 2))
  refine squeeze_zero' ((eventually_ge_atTop (1 : ℝ)).mono (fun x hx =>
    mul_nonneg (Real.rpow_nonneg (by linarith only [hx]) p) (Real.exp_pos _).le)) ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have he : Real.exp (-c * (x ^ 2 - K ^ 2)) = Real.exp (c * K ^ 2) * Real.exp (-c * x ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hb := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by linarith only [hx] : 0 ≤ 1 + x)
      (by linarith only [hx] : 1 + x ≤ 2 * x) hp)
    (Real.exp_pos (-c * (x ^ 2 - K ^ 2))).le
  simpa only [Real.mul_rpow (show (0 : ℝ) ≤ 2 by norm_num) (zero_le_one.trans hx), he,
    mul_assoc, mul_left_comm (Real.exp (c * K ^ 2))] using hb

theorem tendsto_zero_of_bound {c p K A : ℝ} {u : ℝ → ℝ}
    (hc : 0 < c) (hp : 0 ≤ p)
    (hb : ∀ x ∈ Set.Ici K, |u x| ≤ A * ((1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2)))) :
    Tendsto u atTop (𝓝 0) := by
  exact squeeze_zero_norm'
    ((eventually_ge_atTop K).mono (fun x hx => (Real.norm_eq_abs _).trans_le (hb x hx)))
    (by simpa only [mul_zero] using (tendsto_weight_zero hc hp K).const_mul A)

end GiantVortex.HalfLineGaussian
end
