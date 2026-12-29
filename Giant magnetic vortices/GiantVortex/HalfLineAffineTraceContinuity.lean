module

public import GiantVortex.HalfLineAffineTraceDerivative

/-! Joint continuity of the physical trace after restoring its affine background. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

set_option backward.isDefEq.respectTransparency false in
theorem continuousOn_affine_leftTrace {A : Type*} [TopologicalSpace A]
    {K : ℝ} {w dw : C(Ici K,ℝ)} {s : Set A}
    (Z : A → WithLp 1 (Jet K w dw × Jet K w dw)) (x : Ici K)
    (b bp : A → ℝ) (hb : ContinuousOn b s) (hbp : ContinuousOn bp s)
    (h : ContinuousOn (fun a => leftTraceCLM x (Z a)) s) :
    ContinuousOn (fun a =>
      ![value (Z a).fst x,b a+value (Z a).snd x,-velocity (Z a).fst x,-(bp a+velocity (Z a).snd x)]) s := by
  have hback : ContinuousOn (fun a => (![0,b a,0,-bp a] : Fin 4 → ℝ)) s := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact continuousOn_const
    · exact hb
    · exact continuousOn_const
    · exact hbp.neg
  convert h.add hback using 1
  funext a i
  change _ = (leftTraceCLM x (Z a)) i + (![0,b a,0,-bp a] : Fin 4 → ℝ) i
  rw [leftTraceCLM_apply]
  fin_cases i
  · change value (Z a).fst x = value (Z a).fst x+0
    exact (add_zero _).symm
  · change b a+value (Z a).snd x = value (Z a).snd x+b a
    exact add_comm _ _
  · change -velocity (Z a).fst x = -velocity (Z a).fst x+0
    exact (add_zero _).symm
  · change -(bp a+velocity (Z a).snd x) = -velocity (Z a).snd x + -bp a
    ring

end GiantVortex.HalfLineC1
end
