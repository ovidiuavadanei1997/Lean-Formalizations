module

public import GiantVortex.HalfLineWeightedJetConstruction
public import GiantVortex.HalfLineWeightedJetAlgebra
import Mathlib.Tactic.Ring

/-! Canonical change of weights preserving the physical value and derivative.
The exact norm factor is obtained from the two separate coordinate bounds. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

theorem exists_reweighted_jet {a A : ℝ} {w0 w1 v0 v1 : C(Ici a, ℝ)}
    (hw0 : ∀ x, 0 < w0 x) (hw1 : ∀ x, 0 < w1 x)
    (hv0 : ∀ x, 0 < v0 x) (hv1 : ∀ x, 0 < v1 x) (hA : 0 ≤ A)
    (h0 : ∀ x, w0 x ≤ A*v0 x) (h1 : ∀ x, w1 x ≤ A*v1 x) (z : Jet a w0 w1) :
    ∃ u : Jet a v0 v1, (∀ x, value u x = value z x ∧ velocity u x = velocity z x) ∧
      ‖u‖ ≤ A*‖z‖ := by
  have hb0 : ∀ x : Ici a, |extend (value z) x| ≤ (A*‖z.val.fst‖)*v0 x := by
    intro x
    rw [extend_coe]
    change |w0 x * z.val.fst x| ≤ _
    rw [abs_mul, abs_of_pos (hw0 x)]
    exact (mul_le_mul (h0 x)
      ((Real.norm_eq_abs _).symm.trans_le (z.val.fst.norm_coe_le_norm x))
      (abs_nonneg _) (mul_nonneg hA (hv0 x).le)).trans_eq (mul_right_comm _ _ _)
  have hb1 : ∀ x : Ici a, |extend (velocity z) x| ≤ (A*‖z.val.snd‖)*v1 x := fun x => by
    simpa only [extend_coe, velocity, ContinuousMap.mul_apply,
      BoundedContinuousFunction.coe_toContinuousMap, abs_mul, abs_of_pos (hw1 x)] using
      (mul_le_mul (h1 x)
        ((Real.norm_eq_abs _).symm.trans_le (z.val.snd.norm_coe_le_norm x))
        (abs_nonneg _) (mul_nonneg hA (hv1 x).le)).trans_eq (mul_right_comm _ _ _)
  obtain ⟨u, hu, hnorm⟩ := exists_jet_of_bounds hv0 hv1
    (mul_nonneg hA (norm_nonneg z.val.fst)) (mul_nonneg hA (norm_nonneg z.val.snd))
    (fun x hx => (hasDerivWithinAt_extend_of_mem z.property ⟨x,hx⟩).congr_deriv
      (extend_coe (velocity z) ⟨x,hx⟩).symm)
    (extend (velocity z)).continuous.continuousOn hb0 hb1
  exact ⟨u, fun x => ⟨(hu x).1.trans (extend_coe _ x), (hu x).2.trans (extend_coe _ x)⟩,
    hnorm.trans_eq ((mul_add _ _ _).symm.trans (congrArg (A*·) (norm_eq z).symm))⟩

end GiantVortex.HalfLineC1
end
