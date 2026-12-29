module

public import GiantVortex.ContinuousIntervalJet
public import GiantVortex.Frozen.IntervalWeightedQuotientV1
public import GiantVortex.Frozen.IntervalSourceNormV1
public import GiantVortex.Frozen.IntervalJetNormV1

/-! Pointwise access to the literal weighted supremum norms. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

theorem sourceNorm_nonneg {a b : ℝ} (w : C(Icc a b, ℝ))
    (hw : ∀ x, w x ≠ 0) (f : C(Icc a b, ℝ)) : 0 ≤ sourceNorm w hw f :=
  norm_nonneg _

/-- Recover the pointwise bound from the weighted supremum norm. -/
theorem abs_le_sourceNorm_mul {a b : ℝ} (w : C(Icc a b, ℝ))
    (hw : ∀ x, 0 < w x) (f : C(Icc a b, ℝ)) (x : Icc a b) :
    |f x| ≤ sourceNorm w (fun y => ne_of_gt (hw y)) f * w x := by
  apply (div_le_iff₀ (hw x)).mp
  simpa only [sourceNorm, quotient, ContinuousMap.coe_mk, Real.norm_eq_abs,
    abs_div, abs_of_pos (hw x)] using
    (quotient w f (fun y => ne_of_gt (hw y))).norm_coe_le_norm x

/-- A pointwise weighted estimate bounds the supremum norm. -/
theorem sourceNorm_le {a b : ℝ} (w : C(Icc a b, ℝ))
    (hw : ∀ x, 0 < w x) (f : C(Icc a b, ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ C * w x) :
    sourceNorm w (fun x => ne_of_gt (hw x)) f ≤ C := by
  apply (ContinuousMap.norm_le _ hC).mpr
  exact fun x => by
    simpa only [quotient, ContinuousMap.coe_mk, Real.norm_eq_abs,
      abs_div, abs_of_pos (hw x)] using (div_le_iff₀ (hw x)).mpr (hf x)

theorem jetNorm_nonneg {a b : ℝ} (w0 w1 : C(Icc a b, ℝ))
    (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0) (z : Jet a b) :
    0 ≤ jetNorm w0 w1 h0 h1 z :=
  add_nonneg (sourceNorm_nonneg w0 h0 _) (sourceNorm_nonneg w1 h1 _)

/-- Separate value and derivative estimates give the literal sum norm bound. -/
theorem jetNorm_le {a b : ℝ} (w0 w1 : C(Icc a b, ℝ))
    (h0 : ∀ x, 0 < w0 x) (h1 : ∀ x, 0 < w1 x) (z : Jet a b)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : ∀ x, |value z x| ≤ A * w0 x)
    (hd : ∀ x, |velocity z x| ≤ B * w1 x) :
    jetNorm w0 w1 (fun x => ne_of_gt (h0 x)) (fun x => ne_of_gt (h1 x)) z ≤ A + B :=
  add_le_add (sourceNorm_le w0 h0 _ hA hv) (sourceNorm_le w1 h1 _ hB hd)

end GiantVortex.IntervalC1
end
