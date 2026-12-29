module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The full interval H² space, with no prescribed boundary values. -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace GiantVortex

/-- The L² graph of two weak derivatives, tested on all smooth interior tests. -/
def IntervalH2 (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a b : ℝ) : Type _ :=
  {z : PiLp 2 (fun _ : Fin 3 => Lp F 2 (volume.restrict (Icc a b))) //
    ∀ (i : Fin 2) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ t in Icc a b, φ t • z i.succ t) =
        -(∫ t in Icc a b, deriv φ t • z i.castSucc t)}

end GiantVortex
end
