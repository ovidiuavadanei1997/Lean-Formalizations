module

public import GiantVortex.MovingPowerGaussianAbsorption
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Gaussian suppression of both growing endpoint jets from the absolute
coefficient bound, quadratic action and a controlled endpoint logarithmic slope. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.GrowingEndpointSuppression

theorem moving_gaussian_tendsto_zero {ι : Type*} {l : Filter ι} {R : ι → ℝ}
    (hR : ∀ i, 0 ≤ R i) (hRinf : Tendsto R l atTop) (A : ℝ) {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun i => A * R i ^ 2 * Real.exp (-c * (R i ^ α) ^ 2)) l (𝓝 0) := by
  have ht := ((GaussianPolynomialAbsorption.tendsto_rpow_mul_exp_neg_rpow 2 hc
    (mul_pos hα zero_lt_two)).const_mul A).comp hRinf
  simp only [mul_zero] at ht
  apply ht.congr
  intro i
  dsimp only [Function.comp_apply]
  rw [Real.rpow_mul (hR i) α 2, Real.rpow_two, Real.rpow_two]
  ring

theorem normalized_growing_jets_tendsto_zero {ι : Type*} {l : Filter ι}
    {R S B g gp κ : ι → ℝ} {κ₀ A c K α : ℝ}
    (hR : ∀ i, 0 < R i) (hRinf : Tendsto R l atTop)
    (hA : 0 ≤ A) (hc : 0 < c) (hK : 0 < K) (hα : 0 < α)
    (hκ : Tendsto κ l (𝓝 κ₀))
    (hdata : ∀ᶠ i in l, 0 ≤ g i ∧ gp i = g i * κ i ∧
      (R i ^ α) ^ 2 / (4 * K) ≤ S i ∧
      |B i| * g i ≤ A * R i ^ 2 * Real.exp (-S i) * Real.exp (-c * (R i ^ α) ^ 2)) :
    Tendsto (fun i => (Real.sqrt (R i))⁻¹ * |B i| * (|g i| + |gp i|)) l (𝓝 0) := by
  have hrate : 0 < 1 / (4 * K) := one_div_pos.mpr (mul_pos (by norm_num) hK)
  have hgauss := moving_gaussian_tendsto_zero (fun i => (hR i).le) hRinf A hrate hα
  have hupper : ∀ᶠ i in l, |B i| * g i ≤
      A * R i ^ 2 * Real.exp (-(1 / (4 * K)) * (R i ^ α) ^ 2) := by
    filter_upwards [hdata] with i hi
    have haction := Real.exp_le_exp.mpr (neg_le_neg hi.2.2.1)
    have hcore : Real.exp (-c * (R i ^ α) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
    have hpref : 0 ≤ A * R i ^ 2 := mul_nonneg hA (sq_nonneg _)
    calc
      |B i| * g i ≤ A * R i ^ 2 * Real.exp (-S i) * Real.exp (-c * (R i ^ α) ^ 2) := hi.2.2.2
      _ ≤ (A * R i ^ 2 * Real.exp (-((R i ^ α) ^ 2 / (4 * K)))) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left haction hpref) hcore (Real.exp_pos _).le
          (mul_nonneg hpref (Real.exp_pos _).le)
      _ = _ := by rw [mul_one]; congr 2; ring
  have hu : Tendsto (fun i => |B i| * g i) l (𝓝 0) :=
    squeeze_zero' (hdata.mono (fun i hi => mul_nonneg (abs_nonneg _) hi.1)) hupper hgauss
  have hinv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hRinf)
  have ht := (hinv.mul hu).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hκ.abs)
  simp only [mul_zero, zero_mul] at ht
  apply ht.congr'
  filter_upwards [hdata] with i hi
  dsimp only [Function.comp_apply]
  rw [hi.2.1, abs_mul, abs_of_nonneg hi.1]
  ring

end GiantVortex.GrowingEndpointSuppression
end
