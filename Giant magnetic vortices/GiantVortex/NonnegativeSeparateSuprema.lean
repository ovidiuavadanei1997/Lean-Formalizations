module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-! Separate nonempty bounded images for a pointwise sum estimate. -/

public section
open Set
namespace GiantVortex.ClosedRay

theorem separate_suprema_le_of_pointwise_sum {ι : Type*} {s : Set ι}
    {f g : ι → ℝ} {T : ℝ}
    (hs : s.Nonempty) (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x)
    (hbound : ∀ x ∈ s, f x + g x ≤ T) :
    BddAbove (f '' s) ∧ BddAbove (g '' s) ∧
      (f '' s).Nonempty ∧ (g '' s).Nonempty ∧
      sSup (f '' s) + sSup (g '' s) ≤ 2 * T := by
  have hfbound : ∀ x ∈ s, f x ≤ T := fun x hx => (le_add_of_nonneg_right (hg x hx)).trans (hbound x hx)
  have hgbound : ∀ x ∈ s, g x ≤ T := fun x hx => (le_add_of_nonneg_left (hf x hx)).trans (hbound x hx)
  have hfb : ∀ y ∈ f '' s, y ≤ T := fun _ hy => hy.elim (fun x hx => hx.2.symm.trans_le (hfbound x hx.1))
  have hgb : ∀ y ∈ g '' s, y ≤ T := fun _ hy => hy.elim (fun x hx => hx.2.symm.trans_le (hgbound x hx.1))
  refine ⟨⟨T, hfb⟩, ⟨T, hgb⟩, hs.image f, hs.image g, ?_⟩
  linarith only [csSup_le (hs.image f) hfb, csSup_le (hs.image g) hgb]

end GiantVortex.ClosedRay
end
