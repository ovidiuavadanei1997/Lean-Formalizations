module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.Monotone
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Nonempty bounded absolute-value images with their exact right-endpoint suprema. -/

public section
open Set
namespace GiantVortex.ClosedRay

theorem abs_image_Icc_sup_eq_endpoint {f : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hnonneg : ∀ r ∈ Icc (0 : ℝ) L, 0 ≤ f r)
    (hmono : MonotoneOn f (Icc 0 L)) :
    BddAbove ((fun r => |f r|) '' Icc 0 L) ∧
      ((fun r => |f r|) '' Icc 0 L).Nonempty ∧
      sSup ((fun r => |f r|) '' Icc 0 L) = f L := by
  have hLmem : L ∈ Icc (0 : ℝ) L := ⟨hL, le_rfl⟩
  have hmem : f L ∈ (fun r => |f r|) '' Icc 0 L := ⟨L, hLmem, abs_of_nonneg (hnonneg L hLmem)⟩
  have hbound : ∀ z ∈ (fun r => |f r|) '' Icc 0 L, z ≤ f L := fun z hz => by
    obtain ⟨r, hr, rfl⟩ := hz
    simpa only [abs_of_nonneg (hnonneg r hr)] using hmono hr hLmem hr.2
  have hb : BddAbove ((fun r => |f r|) '' Icc 0 L) := ⟨f L, hbound⟩
  have hne : ((fun r => |f r|) '' Icc 0 L).Nonempty := ⟨f L, hmem⟩
  exact ⟨hb, hne, le_antisymm (csSup_le hne hbound) (le_csSup hb hmem)⟩

end GiantVortex.ClosedRay
end
