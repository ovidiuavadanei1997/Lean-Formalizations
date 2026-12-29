module

public import GiantVortex.HalfLineWeightedJetAlgebra
public import GiantVortex.HalfLineGaussianWeightPositivity

/-! The four physical coordinates are bounded by the literal sum norm. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineGaussian

set_option backward.isDefEq.respectTransparency false in
theorem pointwise_sum_le {K c p : ℝ} (ha : -1 < K)
    (z : WithLp 1 (HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p) ×
      HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p))) (x : Ici K) :
    |HalfLineC1.value z.fst x|+|HalfLineC1.value z.snd x|+(1+(x:ℝ))⁻¹*
      (|HalfLineC1.velocity z.fst x|+|HalfLineC1.velocity z.snd x|) ≤
      ‖z‖*weight ha c p x := by
  have hx : 0 < 1+(x:ℝ) := by linarith only [ha,show K ≤ (x:ℝ) from x.property]
  have hw := weight_pos ha c p x
  have hleft : |HalfLineC1.value z.fst x|+|HalfLineC1.value z.snd x|+(1+(x:ℝ))⁻¹*
      (|HalfLineC1.velocity z.fst x|+|HalfLineC1.velocity z.snd x|) =
      weight ha c p x * (|z.fst.val.fst x|+|z.fst.val.snd x|+
        (|z.snd.val.fst x|+|z.snd.val.snd x|)) := by
    change |weight ha c p x*z.fst.val.fst x|+|weight ha c p x*z.snd.val.fst x|+
      (1+(x:ℝ))⁻¹*(|(1+(x:ℝ))*weight ha c p x*z.fst.val.snd x|+
        |(1+(x:ℝ))*weight ha c p x*z.snd.val.snd x|) = _
    simp only [abs_mul,abs_of_pos hx,abs_of_pos hw]
    field_simp
    ring
  rw [hleft,WithLp.prod_norm_eq_of_L1,HalfLineC1.norm_eq,HalfLineC1.norm_eq,mul_comm]
  simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add (z.fst.val.fst.norm_coe_le_norm x) (z.fst.val.snd.norm_coe_le_norm x))
      (add_le_add (z.snd.val.fst.norm_coe_le_norm x) (z.snd.val.snd.norm_coe_le_norm x))) hw.le

end GiantVortex.HalfLineGaussian
end
