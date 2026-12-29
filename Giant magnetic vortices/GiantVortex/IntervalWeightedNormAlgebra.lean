module

public import GiantVortex.IntervalWeightedNorm

/-! Elementary algebra for the literal sum of weighted supremum norms. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

/-- The weighted quotient preserves sums. -/
theorem quotient_add {a b : ℝ} (w : C(Icc a b, ℝ))
    (hw : ∀ x, w x ≠ 0) (f g : C(Icc a b, ℝ)) :
    quotient w (f + g) hw = quotient w f hw + quotient w g hw := by
  ext x
  exact add_div (f x) (g x) (w x)

/-- The weighted quotient preserves scalar multiples. -/
theorem quotient_smul {a b : ℝ} (w : C(Icc a b, ℝ))
    (hw : ∀ x, w x ≠ 0) (c : ℝ) (f : C(Icc a b, ℝ)) :
    quotient w (c • f) hw = c • quotient w f hw := by
  ext x
  exact mul_div_assoc c (f x) (w x)

/-- Triangle inequality for the weighted supremum norm. -/
theorem sourceNorm_add_le {a b : ℝ} (w : C(Icc a b, ℝ))
    (hw : ∀ x, w x ≠ 0) (f g : C(Icc a b, ℝ)) :
    sourceNorm w hw (f + g) ≤ sourceNorm w hw f + sourceNorm w hw g := by
  dsimp only [sourceNorm]
  rw [quotient_add]
  exact norm_add_le _ _

/-- Absolute homogeneity of the weighted supremum norm. -/
theorem sourceNorm_smul {a b : ℝ} (w : C(Icc a b, ℝ))
    (hw : ∀ x, w x ≠ 0) (c : ℝ) (f : C(Icc a b, ℝ)) :
    sourceNorm w hw (c • f) = |c| * sourceNorm w hw f := by
  dsimp only [sourceNorm]
  rw [quotient_smul, norm_smul, Real.norm_eq_abs]

/-- The weighted supremum norm is unchanged by negation. -/
theorem sourceNorm_neg {a b : ℝ} (w : C(Icc a b, ℝ))
    (hw : ∀ x, w x ≠ 0) (f : C(Icc a b, ℝ)) :
    sourceNorm w hw (-f) = sourceNorm w hw f := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using sourceNorm_smul w hw (-1) f

/-- Triangle inequality for a difference of weighted forcings. -/
theorem sourceNorm_sub_le {a b : ℝ} (w : C(Icc a b, ℝ))
    (hw : ∀ x, w x ≠ 0) (f g : C(Icc a b, ℝ)) :
    sourceNorm w hw (f - g) ≤ sourceNorm w hw f + sourceNorm w hw g := by
  simpa only [sub_eq_add_neg, sourceNorm_neg] using sourceNorm_add_le w hw f (-g)

/-- Triangle inequality for the literal sum of the value and velocity norms. -/
theorem jetNorm_add_le {a b : ℝ} (w0 w1 : C(Icc a b, ℝ))
    (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0) (z u : Jet a b) :
    jetNorm w0 w1 h0 h1 (z + u) ≤ jetNorm w0 w1 h0 h1 z + jetNorm w0 w1 h0 h1 u := by
  calc
    _ ≤ (sourceNorm w0 h0 (value z) + sourceNorm w0 h0 (value u)) +
        (sourceNorm w1 h1 (velocity z) + sourceNorm w1 h1 (velocity u)) :=
      add_le_add (sourceNorm_add_le w0 h0 (value z) (value u))
        (sourceNorm_add_le w1 h1 (velocity z) (velocity u))
    _ = _ := add_add_add_comm _ _ _ _

/-- Absolute homogeneity for the literal sum norm on intrinsic jets. -/
theorem jetNorm_smul {a b : ℝ} (w0 w1 : C(Icc a b, ℝ))
    (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0) (c : ℝ) (z : Jet a b) :
    jetNorm w0 w1 h0 h1 (c • z) = |c| * jetNorm w0 w1 h0 h1 z := by
  change sourceNorm w0 h0 (c • value z) + sourceNorm w1 h1 (c • velocity z) = _
  rw [sourceNorm_smul, sourceNorm_smul, ← mul_add]
  rfl

/-- Negation preserves the weighted jet norm. -/
theorem jetNorm_neg {a b : ℝ} (w0 w1 : C(Icc a b, ℝ))
    (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0) (z : Jet a b) :
    jetNorm w0 w1 h0 h1 (-z) = jetNorm w0 w1 h0 h1 z := by
  change sourceNorm w0 h0 (-value z) + sourceNorm w1 h1 (-velocity z) = _
  rw [sourceNorm_neg, sourceNorm_neg]
  rfl

/-- The weighted jet norm bounds a difference by the sum of the two norms. -/
theorem jetNorm_sub_le {a b : ℝ} (w0 w1 : C(Icc a b, ℝ))
    (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0) (z u : Jet a b) :
    jetNorm w0 w1 h0 h1 (z - u) ≤ jetNorm w0 w1 h0 h1 z + jetNorm w0 w1 h0 h1 u := by
  simpa only [sub_eq_add_neg, jetNorm_neg] using jetNorm_add_le w0 w1 h0 h1 z (-u)

end GiantVortex.IntervalC1
end
