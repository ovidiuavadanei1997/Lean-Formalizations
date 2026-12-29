module

public import GiantVortex.Frozen.IntervalContinuousPairV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Literal interval semantics for the weighted Green construction. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

@[expose] def jetSubmodule (a b : ℝ) : Submodule ℝ (Pair a b) := by
  refine {
    carrier := {z | ∃ f : ℝ → ℝ,
      (∀ x : Icc a b, f x = z.1 x) ∧
      ∀ x : Icc a b, HasDerivWithinAt f (z.2 x) (Icc a b) (x : ℝ)}
    zero_mem' := ⟨fun _ => 0, fun _ => rfl, fun _ => hasDerivWithinAt_const _ _ _⟩
    add_mem' := by
      rintro z w ⟨f, hf, hfd⟩ ⟨g, hg, hgd⟩
      exact ⟨f + g, fun x => by change f x + g x = z.1 x + w.1 x; rw [hf x, hg x],
        fun x => (hfd x).add (hgd x)⟩
    smul_mem' := by
      rintro c z ⟨f, hf, hfd⟩
      exact ⟨fun t => c * f t,
        fun x => by change c * f x = c * z.1 x; rw [hf x],
        fun x => (hfd x).const_mul c⟩ }

end GiantVortex.IntervalC1
end
