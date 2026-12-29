module

public import GiantVortex.HalfLineWeightedJetTrace
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Amplitude differentiation of the physical Cauchy trace with its fixed background. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivWithinAt_affine_leftTrace {K C : ℝ} {w dw : C(Ici K,ℝ)}
    {s : Set ℝ} {Z : ℝ → WithLp 1 (Jet K w dw × Jet K w dw)}
    {dZ : WithLp 1 (Jet K w dw × Jet K w dw)} (x : Ici K) (b bp : ℝ)
    (h : HasDerivWithinAt Z dZ s C) :
    HasDerivWithinAt (fun t =>
      ![value (Z t).fst x,b+value (Z t).snd x,-velocity (Z t).fst x,-(bp+velocity (Z t).snd x)])
      ![value dZ.fst x,value dZ.snd x,-velocity dZ.fst x,-velocity dZ.snd x] s C := by
  have hh := (hasDerivWithinAt_leftTrace x h).add_const (![0,b,0,-bp] : Fin 4 → ℝ)
  rw [leftTraceCLM_apply] at hh
  convert hh using 1
  funext t i
  rw [leftTraceCLM_apply]
  fin_cases i
  · change value (Z t).fst x = value (Z t).fst x+0
    exact (add_zero _).symm
  · change b+value (Z t).snd x = value (Z t).snd x+b
    exact add_comm _ _
  · change -velocity (Z t).fst x = -velocity (Z t).fst x+0
    exact (add_zero _).symm
  · change -(bp+velocity (Z t).snd x) = -velocity (Z t).snd x + -bp
    ring

end GiantVortex.HalfLineC1
end
