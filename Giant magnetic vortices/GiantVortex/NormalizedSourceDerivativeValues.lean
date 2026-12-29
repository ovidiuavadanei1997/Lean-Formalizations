module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! Pointwise identification of the derivatives of the normalized nonlinear
sources. All differentiation takes place in Banach spaces before Green integration. -/

noncomputable section
public section
open scoped BoundedContinuousFunction
namespace GiantVortex.NonlinearLeft

set_option backward.isDefEq.respectTransparency false in
theorem normalized_source_derivative_values {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace T]
    (a b : E →L[ℝ] ℝ) (Ns Nm : E → (T →ᵇ ℝ))
    (Ls Lm : E →L[ℝ] (T →ᵇ ℝ)) (z u : E) (x : T) (w G β : ℝ)
    (hNs : HasFDerivAt Ns Ls z) (hNm : HasFDerivAt Nm Lm z)
    (hNsval : ∀ v, w*Ns v x = (2*G*b v+(b v)^2+β*(a v)^2)*a v)
    (hNmval : ∀ v, w*Nm v x = 2*(G+b v)*(a v)^2) :
    w*Ls u x = (2*G*b z+(b z)^2+3*β*(a z)^2)*a u+2*(G+b z)*a z*b u ∧
    w*Lm u x = 4*(G+b z)*a z*a u+2*(a z)^2*b u := by
  have hline : HasDerivAt (fun t : ℝ => z+t • u) u 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
  have ha := a.hasFDerivAt.comp_hasDerivAt 0 hline
  have hb := b.hasFDerivAt.comp_hasDerivAt 0 hline
  have hNs0 : HasFDerivAt Ns Ls (z+(0:ℝ) • u) := by simpa only [zero_smul,add_zero] using hNs
  have hNm0 : HasFDerivAt Nm Lm (z+(0:ℝ) • u) := by simpa only [zero_smul,add_zero] using hNm
  have hs := ((BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
    (hNs0.comp_hasDerivAt 0 hline)).const_mul w
  have hm := ((BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
    (hNm0.comp_hasDerivAt 0 hline)).const_mul w
  have hs' : HasDerivAt
      (fun t : ℝ => (2*G*b (z+t • u)+(b (z+t • u))^2+β*(a (z+t • u))^2)*a (z+t • u))
      ((2*G*b z+(b z)^2+3*β*(a z)^2)*a u+2*(G+b z)*a z*b u) 0 := by
    apply ((((hb.const_mul (2*G)).fun_add (hb.pow 2)).fun_add
      ((ha.pow 2).const_mul β)).fun_mul ha).congr_deriv
    simp only [Function.comp_apply,Pi.pow_apply,zero_smul,add_zero]
    ring
  have hm' : HasDerivAt
      (fun t : ℝ => 2*(G+b (z+t • u))*(a (z+t • u))^2)
      (4*(G+b z)*a z*a u+2*(a z)^2*b u) 0 := by
    apply (((hb.const_add G).fun_mul (ha.pow 2)).const_mul 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun _ => mul_assoc _ _ _)) |>.congr_deriv
    simp only [Function.comp_apply,Pi.pow_apply,zero_smul,add_zero]
    ring
  have hfs : (fun t : ℝ => w*Ns (z+t • u) x) =
      (fun t => (2*G*b (z+t • u)+(b (z+t • u))^2+β*(a (z+t • u))^2)*a (z+t • u)) :=
    funext (fun t => hNsval _)
  have hfm : (fun t : ℝ => w*Nm (z+t • u) x) =
      (fun t => 2*(G+b (z+t • u))*(a (z+t • u))^2) := funext (fun t => hNmval _)
  change HasDerivAt (fun t => w*Ns (z+t • u) x) (w*Ls u x) 0 at hs
  change HasDerivAt (fun t => w*Nm (z+t • u) x) (w*Lm u x) 0 at hm
  rw [hfs] at hs
  rw [hfm] at hm
  exact ⟨hs.unique hs',hm.unique hm'⟩

end GiantVortex.NonlinearLeft
end
