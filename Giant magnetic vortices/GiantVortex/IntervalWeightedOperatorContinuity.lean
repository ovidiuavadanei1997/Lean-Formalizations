module

public import GiantVortex.IntervalWeightedJetEquivalence
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! Weighted bounds make the finite Green maps continuous in the physical jet topology. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

theorem continuous_of_weighted_bound {a b A : ℝ} (hab : a ≤ b)
    (w0 w1 : C(Icc a b, ℝ)) (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0)
    (hA : 0 ≤ A) (L : C(Icc a b, ℝ) →ₗ[ℝ] Jet a b)
    (hbound : ∀ F, jetNorm w0 w1 h0 h1 (L F) ≤ A * sourceNorm w1 h1 F) :
    Continuous L := by
  obtain ⟨S,_hclosed,e,he⟩ := exists_weighted_jet_equiv hab w0 w1 h0 h1
  have hquot : ∀ F : C(Icc a b, ℝ),
      sourceNorm w1 h1 F ≤ ‖quotient w1 1 h1‖ * ‖F‖ := by
    intro F
    have heq : quotient w1 F h1 = quotient w1 1 h1 * F := ContinuousMap.ext
      (fun x => (one_div_mul_eq_div (w1 x) (F x)).symm)
    exact (congrArg norm heq).trans_le (norm_mul_le (quotient w1 1 h1) F)
  let B : C(Icc a b, ℝ) →L[ℝ] S := (e.toLinearMap.comp L).mkContinuous
    (A * ‖quotient w1 1 h1‖) (fun F => (he (L F)).trans_le
      ((hbound F).trans ((mul_le_mul_of_nonneg_left (hquot F) hA).trans_eq
        (mul_assoc A _ _).symm)))
  exact (e.symm.continuous.comp B.continuous).congr (fun F => e.symm_apply_apply (L F))

end GiantVortex.IntervalC1
end
