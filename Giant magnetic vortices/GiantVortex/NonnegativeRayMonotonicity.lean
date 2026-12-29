module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Monotone

/-! Extend a nonnegative increasing positive-ray function through its zero value. -/

public section
open Set
namespace GiantVortex.ClosedRay

theorem nonnegative_monotoneOn_Ici_of_Ioi {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hpos : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ f r)
    (hmono : MonotoneOn f (Ioi 0)) :
    (∀ r ∈ Ici (0 : ℝ), 0 ≤ f r) ∧ MonotoneOn f (Ici 0) := by
  have hnonneg : ∀ r ∈ Ici (0 : ℝ), 0 ≤ f r := fun r hr => (lt_or_eq_of_le hr).elim (hpos r) (fun heq => by simpa only [← heq, hf0] using (le_refl (0 : ℝ)))
  refine ⟨hnonneg, ?_⟩
  intro x hx y hy hxy
  rcases hx.eq_or_lt with hx | hx
  · simpa only [← hx, hf0] using hnonneg y hy
  · exact hmono hx (hx.trans_le hxy) hxy

end GiantVortex.ClosedRay
end
