module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The connectedness step in the CHMO shooting argument

This is an ordinary conditional topology helper for the argument on printed
page 122 of Chapman--Howison--McLeod--Ockendon (1991). It does not construct
the actual shooting sets or prove their openness, nonemptiness, or disjointness.
-/

public section

namespace GiantVortex.ShootingTopology

/-- Two relatively disjoint open exit sets which both meet the positive
parameter axis leave a positive parameter in neither set. The analytic
proof must supply the hypotheses for the actual CHMO shooting family. -/
theorem exists_positive_outside_two_open_sets
    (Splus Sminus : Set ℝ)
    (hplus : IsOpen Splus) (hminus : IsOpen Sminus)
    (hplus_nonempty : (Set.Ioi (0 : ℝ) ∩ Splus).Nonempty)
    (hminus_nonempty : (Set.Ioi (0 : ℝ) ∩ Sminus).Nonempty)
    (hdisjoint : Disjoint (Set.Ioi (0 : ℝ) ∩ Splus)
      (Set.Ioi (0 : ℝ) ∩ Sminus)) :
    ∃ G : ℝ, 0 < G ∧ G ∉ Splus ∧ G ∉ Sminus := by
  classical
  by_contra hnone
  have hcover : Set.Ioi (0 : ℝ) ⊆ Splus ∪ Sminus := by
    intro G hG
    by_cases hGplus : G ∈ Splus
    · exact Or.inl hGplus
    · by_cases hGminus : G ∈ Sminus
      · exact Or.inr hGminus
      · exact False.elim (hnone ⟨G, hG, hGplus, hGminus⟩)
  obtain ⟨G, hG, hGplus, hGminus⟩ :=
    (isPreconnected_Ioi : IsPreconnected (Set.Ioi (0 : ℝ)))
      Splus Sminus hplus hminus hcover hplus_nonempty hminus_nonempty
  exact (Set.disjoint_left.mp hdisjoint) ⟨hG, hGplus⟩ ⟨hG, hGminus⟩

end GiantVortex.ShootingTopology

end
