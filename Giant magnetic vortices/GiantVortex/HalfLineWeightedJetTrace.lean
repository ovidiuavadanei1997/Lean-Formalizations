module

public import GiantVortex.HalfLineWeightedJetBasic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.FinCases

/-! Continuous linear Cauchy traces, with the left-coordinate derivative signs. -/

noncomputable section
public section
open Set
open scoped BoundedContinuousFunction
namespace GiantVortex.HalfLineC1

@[expose] def valueCLM {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (x : Ici a) :
    Jet a w0 w1 →L[ℝ] ℝ :=
  w0 x • ((BoundedContinuousFunction.evalCLM ℝ x).comp
    ((WithLp.fstL (p := 1) (𝕜 := ℝ) (α := Ici a →ᵇ ℝ) (β := Ici a →ᵇ ℝ)).comp
      (jetSubmodule a w0 w1).subtypeL))

theorem valueCLM_apply {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (x : Ici a)
    (z : Jet a w0 w1) : valueCLM x z = value z x := rfl

@[expose] def velocityCLM {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (x : Ici a) :
    Jet a w0 w1 →L[ℝ] ℝ :=
  w1 x • ((BoundedContinuousFunction.evalCLM ℝ x).comp
    ((WithLp.sndL (p := 1) (𝕜 := ℝ) (α := Ici a →ᵇ ℝ) (β := Ici a →ᵇ ℝ)).comp
      (jetSubmodule a w0 w1).subtypeL))

theorem velocityCLM_apply {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (x : Ici a)
    (z : Jet a w0 w1) : velocityCLM x z = velocity z x := rfl

/-- On left coordinates η = -y, both spatial derivative entries change sign. -/
@[expose] def leftTraceCLM {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (x : Ici a) :
    WithLp 1 ((Jet a w0 w1) × (Jet a w0 w1)) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![
    (valueCLM x).comp (WithLp.fstL (p := 1) (𝕜 := ℝ) ..),
    (valueCLM x).comp (WithLp.sndL (p := 1) (𝕜 := ℝ) ..),
    -((velocityCLM x).comp (WithLp.fstL (p := 1) (𝕜 := ℝ) ..)),
    -((velocityCLM x).comp (WithLp.sndL (p := 1) (𝕜 := ℝ) ..))]

theorem leftTraceCLM_apply {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (x : Ici a)
    (z : WithLp 1 ((Jet a w0 w1) × (Jet a w0 w1))) :
    leftTraceCLM x z = ![value z.fst x, value z.snd x, -velocity z.fst x, -velocity z.snd x] := by
  funext i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivWithinAt_leftTrace {a C : ℝ} {w0 w1 : C(Ici a, ℝ)} (x : Ici a)
    {s : Set ℝ} {F : ℝ → WithLp 1 ((Jet a w0 w1) × (Jet a w0 w1))}
    {F' : WithLp 1 ((Jet a w0 w1) × (Jet a w0 w1))}
    (h : HasDerivWithinAt F F' s C) :
    HasDerivWithinAt (fun t => leftTraceCLM x (F t)) (leftTraceCLM x F') s C := by
  exact (leftTraceCLM (w0 := w0) (w1 := w1) x).hasFDerivAt.comp_hasDerivWithinAt C h

set_option backward.isDefEq.respectTransparency false in
theorem contDiffOn_leftTrace {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (x : Ici a)
    {s : Set ℝ} {F : ℝ → WithLp 1 ((Jet a w0 w1) × (Jet a w0 w1))}
    (h : ContDiffOn ℝ 1 F s) :
    ContDiffOn ℝ 1 (fun t => leftTraceCLM x (F t)) s := by
  exact (leftTraceCLM (w0 := w0) (w1 := w1) x).contDiff.comp_contDiffOn h

end GiantVortex.HalfLineC1
end
