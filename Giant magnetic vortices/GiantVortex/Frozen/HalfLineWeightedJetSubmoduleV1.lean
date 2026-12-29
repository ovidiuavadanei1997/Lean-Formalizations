module

public import GiantVortex.Frozen.HalfLineWeightedPairV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Genuine weighted C¹ compatibility on the closed half-line. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

@[expose] def jetSubmodule (a : ℝ) (w0 w1 : C(Ici a, ℝ)) : Submodule ℝ (Pair a) := by
  refine {
    carrier := {z | ∃ f : ℝ → ℝ,
      (∀ x : Ici a, f x = w0 x * z.fst x) ∧
      ∀ x : Ici a, HasDerivWithinAt f (w1 x * z.snd x) (Ici a) (x : ℝ)}
    zero_mem' := ?_
    add_mem' := ?_
    smul_mem' := ?_ }
  · rintro z v ⟨f, hf, hfd⟩ ⟨g, hg, hgd⟩
    exact ⟨fun t => f t + g t,
      fun x => (congrArg₂ (fun u v : ℝ => u + v) (hf x) (hg x)).trans (mul_add _ _ _).symm,
      fun x => ((hfd x).add (hgd x)).congr_deriv (mul_add _ _ _).symm⟩
  · exact ⟨fun _ => 0, fun x => (mul_zero (w0 x)).symm,
      fun x => (hasDerivWithinAt_const (x : ℝ) (Ici a) (0 : ℝ)).congr_deriv
        (mul_zero (w1 x)).symm⟩
  · rintro c z ⟨f, hf, hfd⟩
    exact ⟨fun t => c * f t,
      fun x => (congrArg (fun u : ℝ => c * u) (hf x)).trans (mul_left_comm _ _ _),
      fun x => ((hfd x).const_mul c).congr_deriv (mul_left_comm _ _ _)⟩

end GiantVortex.HalfLineC1
end
