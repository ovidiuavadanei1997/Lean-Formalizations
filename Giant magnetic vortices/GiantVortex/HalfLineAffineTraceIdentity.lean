module

public import GiantVortex.HalfLineJetDerivativeEquality
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Half-line value agreement identifies every original-coordinate entry of
an affine Cauchy trace, including its endpoint derivative signs. -/

public section
open Set
namespace GiantVortex.HalfLineC1

theorem affine_leftTrace_eq {K : ℝ} {w dw : C(Ici K, ℝ)}
    (z0 z1 : Jet K w dw) (f g : ℝ → ℝ) (s : ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hvalues : ∀ x : Ici K,
      value z0 x = f (-(x : ℝ)) ∧ s * (x : ℝ) + value z1 x = g (-(x : ℝ))) :
    ![value z0 ⟨K, le_rfl⟩, s * K + value z1 ⟨K, le_rfl⟩,
      -velocity z0 ⟨K, le_rfl⟩, -(s + velocity z1 ⟨K, le_rfl⟩)] =
      (![f (-K), g (-K), deriv f (-K), deriv g (-K)] : Fin 4 → ℝ) := by
  have hfd (x : ℝ) : HasDerivAt (fun t => f (-t)) (-deriv f (-x)) x := by
    simpa only [Function.comp_def, mul_neg_one] using
      ((hf (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg)
  have hgd (x : ℝ) : HasDerivAt (fun t => g (-t) - s * t) (-deriv g (-x) - s) x := by
    simpa only [Function.comp_def, mul_neg_one, mul_one, id_eq] using
      (((hg (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg).fun_sub
        ((hasDerivAt_id x).const_mul s))
  have hv0 := velocity_eq_of_value_eq z0 (fun t => f (-t))
    (fun t => -deriv f (-t)) (fun x => (hvalues x).1)
    (fun x => (hfd x).hasDerivWithinAt)
  have hv1 := velocity_eq_of_value_eq z1 (fun t => g (-t) - s * t)
    (fun t => -deriv g (-t) - s) (fun x => eq_sub_of_add_eq' (hvalues x).2)
    (fun x => (hgd x).hasDerivWithinAt)
  simp only [(hvalues ⟨K, le_rfl⟩).1, (hvalues ⟨K, le_rfl⟩).2,
    hv0 ⟨K, le_rfl⟩, hv1 ⟨K, le_rfl⟩, neg_neg, ← add_sub_assoc, add_sub_cancel_left]

end GiantVortex.HalfLineC1
end
