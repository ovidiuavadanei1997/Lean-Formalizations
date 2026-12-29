module

public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.NormNum

/-! Banach's theorem on the actual complete invariant subset. -/

public section
open Set
open scoped NNReal
namespace GiantVortex

theorem existsUnique_fixedPoint_in_complete_set {E : Type*} [MetricSpace E]
    {s : Set E} (hs : IsComplete s) (hne : s.Nonempty) (f : E → E)
    (hf : MapsTo f s s)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ (1/3 : ℝ)*dist x y) :
    ∃! x : E, x ∈ s ∧ f x = x := by
  have hc : ContractingWith (1/3 : ℝ≥0) (hf.restrict f s s) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun x y => by
      simpa only [Subtype.dist_eq, MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hLip x x.property y y.property)⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hfy, _⟩ := hc.exists_fixedPoint' hs hf hx (edist_ne_top x (f x))
  exact ⟨y, ⟨hy, hfy⟩, fun z hz => congrArg Subtype.val (hc.fixedPoint_unique'
    (show Function.IsFixedPt (hf.restrict f s s) (⟨z,hz.1⟩ : s) from Subtype.ext hz.2)
    (show Function.IsFixedPt (hf.restrict f s s) (⟨y,hy⟩ : s) from Subtype.ext hfy))⟩

end GiantVortex
end
