module

public import GiantVortex.HalfLineWeightedJetBasic

/-! Pointwise estimates and exact normalization for weighted half-line jets. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

theorem norm_value_le {a : ℝ} {w0 w1 : C(Ici a, ℝ)}
    (z : Jet a w0 w1) (x : Ici a) : ‖value z x‖ ≤ ‖w0 x‖ * ‖z‖ := by
  exact (norm_mul (w0 x) (z.val.fst x)).le.trans
    (mul_le_mul_of_nonneg_left
      ((z.val.fst.norm_coe_le_norm x).trans (WithLp.norm_fst_le _ z.val)) (norm_nonneg _))

theorem norm_velocity_le {a : ℝ} {w0 w1 : C(Ici a, ℝ)}
    (z : Jet a w0 w1) (x : Ici a) : ‖velocity z x‖ ≤ ‖w1 x‖ * ‖z‖ := by
  exact (norm_mul (w1 x) (z.val.snd x)).le.trans
    (mul_le_mul_of_nonneg_left
      ((z.val.snd.norm_coe_le_norm x).trans (WithLp.norm_snd_le _ z.val)) (norm_nonneg _))

theorem value_div_weight {a : ℝ} {w0 w1 : C(Ici a, ℝ)}
    (z : Jet a w0 w1) (x : Ici a) (h : w0 x ≠ 0) :
    value z x / w0 x = z.val.fst x := by
  exact mul_div_cancel_left₀ (z.val.fst x) h

theorem velocity_div_weight {a : ℝ} {w0 w1 : C(Ici a, ℝ)}
    (z : Jet a w0 w1) (x : Ici a) (h : w1 x ≠ 0) :
    velocity z x / w1 x = z.val.snd x := by
  exact mul_div_cancel_left₀ (z.val.snd x) h

theorem norm_le_of_quotient_bounds {a A B : ℝ} {w0 w1 : C(Ici a, ℝ)}
    (z : Jet a w0 w1) (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : ∀ x, ‖value z x / w0 x‖ ≤ A)
    (hd : ∀ x, ‖velocity z x / w1 x‖ ≤ B) : ‖z‖ ≤ A + B := by
  exact (norm_eq z).trans_le (add_le_add
    ((BoundedContinuousFunction.norm_le hA).mpr (fun x =>
      (congrArg norm (value_div_weight z x (h0 x))).symm.trans_le (hv x)))
    ((BoundedContinuousFunction.norm_le hB).mpr (fun x =>
      (congrArg norm (velocity_div_weight z x (h1 x))).symm.trans_le (hd x))))

end GiantVortex.HalfLineC1
end
