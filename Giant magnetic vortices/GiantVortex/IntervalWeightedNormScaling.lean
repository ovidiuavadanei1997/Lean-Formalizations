module

public import GiantVortex.IntervalWeightedNorm

/-! Exact scaling of the two separate weighted suprema. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

theorem sourceNorm_le_scaled {K T A : ℝ} (w v : C(Icc K T, ℝ))
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x) (hA : 0 ≤ A)
    (hwv : ∀ x, w x ≤ A*v x) (F : C(Icc K T, ℝ)) :
    sourceNorm v (fun x => ne_of_gt (hv x)) F ≤
      A*sourceNorm w (fun x => ne_of_gt (hw x)) F :=
  sourceNorm_le v hv F (mul_nonneg hA (sourceNorm_nonneg w _ F)) (fun x =>
    (abs_le_sourceNorm_mul w hw F x).trans
      ((mul_le_mul_of_nonneg_left (hwv x) (sourceNorm_nonneg w _ F)).trans_eq
        ((mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm)))

theorem jetNorm_le_scaled {K T A : ℝ} (w0 w1 v0 v1 : C(Icc K T, ℝ))
    (hw0 : ∀ x, 0 < w0 x) (hw1 : ∀ x, 0 < w1 x)
    (hv0 : ∀ x, 0 < v0 x) (hv1 : ∀ x, 0 < v1 x) (hA : 0 ≤ A)
    (h0 : ∀ x, w0 x ≤ A*v0 x) (h1 : ∀ x, w1 x ≤ A*v1 x) (z : Jet K T) :
    jetNorm v0 v1 (fun x => ne_of_gt (hv0 x)) (fun x => ne_of_gt (hv1 x)) z ≤
      A*jetNorm w0 w1 (fun x => ne_of_gt (hw0 x)) (fun x => ne_of_gt (hw1 x)) z :=
  (add_le_add (sourceNorm_le_scaled w0 v0 hw0 hv0 hA h0 (value z))
    (sourceNorm_le_scaled w1 v1 hw1 hv1 hA h1 (velocity z))).trans_eq
      (mul_add _ _ _).symm

end GiantVortex.IntervalC1
end
