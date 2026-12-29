module

public import GiantVortex.GaussianIntervalWeight
public import GiantVortex.IntervalWeightedNorm

/-! Monotonicity of weighted interval norms under enlargement of the weight. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

/-- Enlarging a positive weight decreases the weighted supremum norm. -/
theorem sourceNorm_mono_weight {K T : ℝ} (w v : C(Icc K T, ℝ))
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x) (hwv : ∀ x, w x ≤ v x)
    (F : C(Icc K T, ℝ)) :
    sourceNorm v (fun x => ne_of_gt (hv x)) F ≤ sourceNorm w (fun x => ne_of_gt (hw x)) F :=
  sourceNorm_le v hv F (sourceNorm_nonneg w _ F) (fun x =>
    (abs_le_sourceNorm_mul w hw F x).trans
      (mul_le_mul_of_nonneg_left (hwv x) (sourceNorm_nonneg w _ F)))

/-- Enlarging both positive jet weights decreases the literal sum norm. -/
theorem jetNorm_mono_weights {K T : ℝ} (w0 w1 v0 v1 : C(Icc K T, ℝ))
    (hw0 : ∀ x, 0 < w0 x) (hw1 : ∀ x, 0 < w1 x)
    (hv0 : ∀ x, 0 < v0 x) (hv1 : ∀ x, 0 < v1 x)
    (h0 : ∀ x, w0 x ≤ v0 x) (h1 : ∀ x, w1 x ≤ v1 x) (z : Jet K T) :
    jetNorm v0 v1 (fun x => ne_of_gt (hv0 x)) (fun x => ne_of_gt (hv1 x)) z ≤
      jetNorm w0 w1 (fun x => ne_of_gt (hw0 x)) (fun x => ne_of_gt (hw1 x)) z :=
  add_le_add (sourceNorm_mono_weight w0 v0 hw0 hv0 h0 (value z))
    (sourceNorm_mono_weight w1 v1 hw1 hv1 h1 (velocity z))

end GiantVortex.IntervalC1
namespace GiantVortex.IntervalGaussian

/-- Gaussian weights increase with the polynomial exponent on a nonnegative interval. -/
theorem weight_mono_exponent {K T p q : ℝ} (ha : -1 < K) (hK : 0 ≤ K)
    (c : ℝ) (hpq : p ≤ q) (x : Icc K T) : weight ha c p x ≤ weight ha c q x :=
  mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (hK.trans x.property.1)) hpq)
    (Real.exp_pos _).le

/-- The derivative/forcing weight has the same monotonicity. -/
theorem derivativeWeight_mono_exponent {K T p q : ℝ} (ha : -1 < K) (hK : 0 ≤ K)
    (c : ℝ) (hpq : p ≤ q) (x : Icc K T) :
    derivativeWeight ha c p x ≤ derivativeWeight ha c q x :=
  mul_le_mul_of_nonneg_left (weight_mono_exponent ha hK c hpq x)
    (add_nonneg zero_le_one (hK.trans x.property.1))

/-- Increasing the polynomial exponent decreases the forcing norm. -/
theorem sourceNorm_mono_exponent {K T p q : ℝ} (ha : -1 < K) (hK : 0 ≤ K)
    (c : ℝ) (hpq : p ≤ q) (F : C(Icc K T, ℝ)) :
    sourceNorm ha c q F ≤ sourceNorm ha c p F :=
  IntervalC1.sourceNorm_mono_weight (derivativeWeight ha c p) (derivativeWeight ha c q)
    (derivativeWeight_pos ha c p) (derivativeWeight_pos ha c q)
    (derivativeWeight_mono_exponent ha hK c hpq) F

/-- Increasing the polynomial exponent decreases the target sum norm. -/
theorem jetNorm_mono_exponent {K T p q : ℝ} (ha : -1 < K) (hK : 0 ≤ K)
    (c : ℝ) (hpq : p ≤ q) (z : IntervalC1.Jet K T) :
    jetNorm ha c q z ≤ jetNorm ha c p z :=
  IntervalC1.jetNorm_mono_weights (weight ha c p) (derivativeWeight ha c p)
    (weight ha c q) (derivativeWeight ha c q) (weight_pos ha c p)
    (derivativeWeight_pos ha c p) (weight_pos ha c q) (derivativeWeight_pos ha c q)
    (weight_mono_exponent ha hK c hpq) (derivativeWeight_mono_exponent ha hK c hpq) z

end GiantVortex.IntervalGaussian
end
