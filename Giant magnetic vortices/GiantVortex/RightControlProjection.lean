module

public import GiantVortex.RightTangentCanonical
import GiantVortex.ExteriorBesselPolynomialSources
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The projection P recovers the magnetic and defect variations in chart
order. After diagonal scaling its value on the planar linear modes is
exactly the parameter vector. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

@[expose] def traceMap (T : ℝ × ℝ → ExteriorC2Space β K) (z : ℝ × ℝ) :=
  cauchyTrace (T z)

@[expose] def projection : (Fin 4 → ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.proj (1 : Fin 4)).prod (-ContinuousLinearMap.proj (0 : Fin 4))

@[expose] def scaling (β : Ioo (0:ℝ) 4) (K : Ioi (0:ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Real.exp (Real.sqrt 2 * (K:ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (Real.exp (Real.sqrt (2*(β:ℝ)) * (K:ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[expose] def scaledProjection (β : Ioo (0:ℝ) 4) (K : Ioi (0:ℝ)) :
    (Fin 4 → ℝ) →L[ℝ] (ℝ × ℝ) := (scaling β K).comp projection

@[expose] def scaledDerivative (T : ℝ × ℝ → ExteriorC2Space β K) (z : ℝ × ℝ) :=
  (scaledProjection β K).comp (fderiv ℝ (traceMap T) z)

theorem projection_apply (x : Fin 4 → ℝ) : projection x = (x 1,-x 0) := rfl

theorem scaledProjection_apply (β : Ioo (0:ℝ) 4) (K : Ioi (0:ℝ)) (x : Fin 4 → ℝ) :
    scaledProjection β K x =
      (Real.exp (Real.sqrt 2 * (K:ℝ)) * x 1,
       Real.exp (Real.sqrt (2*(β:ℝ)) * (K:ℝ)) * (-x 0)) := rfl

theorem scaledProjection_bound (β : Ioo (0:ℝ) 4) (K : Ioi (0:ℝ)) (x : Fin 4 → ℝ) :
    ‖scaledProjection β K x‖ ≤ Real.exp (4*(K:ℝ)) * ‖x‖ := by
  have hm : Real.sqrt (2:ℝ) ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hμ : Real.sqrt (2*(β:ℝ)) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [β.property.2]⟩
  have he {q : ℝ} (h : q ≤ 4) (i : Fin 4) :
      Real.exp (q * (K:ℝ)) * ‖x i‖ ≤ Real.exp (4 * (K:ℝ)) * ‖x‖ :=
    mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h K.property.le))
      (norm_le_pi_norm x i) (norm_nonneg _) (Real.exp_pos _).le
  rw [scaledProjection_apply,Prod.norm_def]
  simp only [norm_mul,Real.norm_eq_abs, Real.abs_exp, abs_neg]
  exact max_le (he hm 1) (he hμ 0)

theorem scaled_state_bound (w : ExteriorC2Space β K) :
    ‖scaledProjection β K (variationState w ⟨K,le_rfl⟩)‖ ≤ ‖w‖ := by
  let y : Ici (K:ℝ) := ⟨K,le_rfl⟩
  have he := ExteriorPolynomial.scaled_fields_le_norm w 0 y
  rw [scaledProjection_apply,Prod.norm_def]
  change max ‖Real.exp (Real.sqrt 2 * (K:ℝ)) * fieldG w 0 y‖
    ‖Real.exp (Real.sqrt (2*(β:ℝ)) * (K:ℝ)) * -(-fieldH w 0 y)‖ ≤ _
  rw [neg_neg,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le he.1 he.2

theorem scaled_modes {L : (ℝ × ℝ) →L[ℝ] ExteriorC2Space β K}
    (hl : basis none L) (x : ℝ × ℝ) :
    scaledProjection β K (variationState (L x) ⟨K,le_rfl⟩) = x := by
  let y : Ici (K:ℝ) := ⟨K,le_rfl⟩
  have h (q a : ℝ) :
      Real.exp (q * (K:ℝ)) * (a * Real.exp (-q * (K:ℝ))) = a := by
    rw [mul_left_comm,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]
  rw [scaledProjection_apply]
  change (Real.exp (Real.sqrt 2 * (K:ℝ)) * fieldG (L x) 0 y,
    Real.exp (Real.sqrt (2*(β:ℝ)) * (K:ℝ)) * -(-fieldH (L x) 0 y)) = x
  rw [neg_neg,(hl x y).1,(hl x y).2]
  exact Prod.ext (h _ _) (h _ _)

end GiantVortex.RightTail
end
