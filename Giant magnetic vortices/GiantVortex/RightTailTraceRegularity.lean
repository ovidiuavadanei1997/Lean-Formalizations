module

public import GiantVortex.RightTailBall
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Evaluation in the original (Φ, Γ) variables is affine and preserves
the differentiability with respect to the two amplitudes. -/

noncomputable section
public section
open Set GiantVortex.PairedHalfLineC2
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

@[expose] def cauchyTrace (u : ExteriorC2Space β K) : Fin 4 → ℝ :=
  let x : Ici (K : ℝ) := ⟨K,le_rfl⟩
  ![1 - fieldH u 0 x, fieldG u 0 x, -fieldH u 1 x, fieldG u 1 x]

theorem trace_smooth (β : Ioo (0 : ℝ) 4) (K : Ioi (0 : ℝ)) :
    ContDiff ℝ 2 (cauchyTrace (β := β) (K := K)) := by
  let x : Ici (K : ℝ) := ⟨K,le_rfl⟩
  let w := expWeight K (Real.sqrt 2)
  let v := expWeight K (Real.sqrt (2 * (β : ℝ)))
  let I := (jetSubmodule K w v).subtypeL
  let G (j : Fin 3) : ExteriorC2Space β K →L[ℝ] ℝ :=
    w x • ((BoundedContinuousFunction.evalCLM ℝ x).comp ((projectG K j).comp I))
  let H (j : Fin 3) : ExteriorC2Space β K →L[ℝ] ℝ :=
    v x • ((BoundedContinuousFunction.evalCLM ℝ x).comp ((projectH K j).comp I))
  have hG (j : Fin 3) : ContDiff ℝ 2 (G j) := by fun_prop
  have hH (j : Fin 3) : ContDiff ℝ 2 (H j) := by fun_prop
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 2 (fun u => 1 - H 0 u)
    exact contDiff_const.sub (hH 0)
  · exact hG 0
  · change ContDiff ℝ 2 (fun u => -H 1 u)
    exact (hH 1).neg
  · exact hG 1

/-- Each chart gives the same fixed points when read as literal integral
equations, with a twice continuously differentiable Cauchy trace. -/
theorem family_solutions {r : Option ℝ} {a : ℝ × ℝ} {b κ : ℝ}
    (h : family β K r a b κ) :
    ∃ U : ℝ × ℝ → ExteriorC2Space β K, ContDiffOn ℝ 2 U disk ∧
      ContDiffOn ℝ 2 (fun z => cauchyTrace (U z)) disk ∧
      ∀ z ∈ disk, ‖U z‖ ≤ b/2 ∧ volterra r (a+z) (U z) (U z) ∧
        ∀ v, ‖v‖ ≤ b → volterra r (a+z) v v → v = U z := by
  obtain ⟨_,_,_,_,_,_,U,hU,hs⟩ := h
  exact ⟨U,hU,(trace_smooth β K).comp_contDiffOn hU, fun z hz =>
    ⟨(hs z hz).1, (hs z hz).2.2⟩⟩

end GiantVortex.RightTail
end
