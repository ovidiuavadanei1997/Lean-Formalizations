module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum

/-! Restricting a C² function preserves its actual first and second within
jets when both carriers have unique derivatives, including their endpoints. -/

public section
open Set
namespace GiantVortex.WithinJetRestriction

theorem first_second_jets_restrict {s t : Set ℝ} {f : ℝ → ℝ}
    (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hf : ContDiffOn ℝ 2 f t) {x : ℝ} (hx : x ∈ s) :
    derivWithin f s x = derivWithin f t x ∧
      derivWithin (derivWithin f s) s x = derivWithin (derivWithin f t) t x := by
  have hd : EqOn (derivWithin f s) (derivWithin f t) s := fun y hy =>
    derivWithin_subset hst (hs y hy) (hf.differentiableOn (by norm_num) y (hst hy))
  exact ⟨hd hx, (derivWithin_congr hd (hd hx)).trans
    (derivWithin_subset hst (hs x hx)
      ((hf.derivWithin ht (by norm_num) : ContDiffOn ℝ 1 (derivWithin f t) t).differentiableOn_one x (hst hx)))⟩

end GiantVortex.WithinJetRestriction
end
