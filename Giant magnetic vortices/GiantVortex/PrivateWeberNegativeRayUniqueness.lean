module

public import GiantVortex.PrivateWeberNegativeRayExtension

/-! Equality on the given tail determines every finite negative continuation.
The rivals have only their actual closed-cut Weber jets; positivity is absent. -/

public section

open Set Real

namespace GiantVortex.PrivateWeberNegativeRayUniqueness

open PrivateWeberNegativeRayExtension PrivateWeberFiniteContinuationExistence

theorem closed_cut_jets_on_Icc (ν b : ℝ) (hb : b < 0)
    (V : C(Iio (0 : ℝ), ℝ × ℝ))
    (hV : ∀ x : Iic b,
      HasDerivWithinAt
        (fun t : ℝ => (V (negativeCut b hb t)).1)
        (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).2
        (Iic b) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (V (negativeCut b hb t)).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) *
          (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).1)
        (Iic b) (x : ℝ)) (a : ℝ) :
    ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s : ℝ => (V (negativeCut b hb s)).1)
        (V (negativeCut b hb t)).2 (Icc a b) t ∧
      HasDerivWithinAt (fun s : ℝ => (V (negativeCut b hb s)).2)
        ((t ^ 2 / 4 - ν / 2) * (V (negativeCut b hb t)).1) (Icc a b) t := by
  intro t ht
  have hj := hV ⟨t, ht.2⟩
  have hsub : Icc a b ⊆ Iic b := fun _ hs => hs.2
  constructor
  · simpa only [negativeCut_of_le b hb ht.2] using hj.1.mono hsub
  · simpa only [negativeCut_of_le b hb ht.2] using hj.2.mono hsub

theorem negative_ray_eq_of_tail_eq (ν c : ℝ) (hc : c < 0)
    (V W : C(Iio (0 : ℝ), ℝ × ℝ))
    (hV : ∀ (b : ℝ) (hb : b < 0) (x : Iic b),
      HasDerivWithinAt
        (fun t : ℝ => (V (negativeCut b hb t)).1)
        (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).2
        (Iic b) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (V (negativeCut b hb t)).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) *
          (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).1)
        (Iic b) (x : ℝ))
    (hW : ∀ (b : ℝ) (hb : b < 0) (x : Iic b),
      HasDerivWithinAt
        (fun t : ℝ => (W (negativeCut b hb t)).1)
        (W ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).2
        (Iic b) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (W (negativeCut b hb t)).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) *
          (W ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).1)
        (Iic b) (x : ℝ))
    (htail : ∀ x : Iic c,
      V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ c from x.property) hc⟩ =
        W ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ c from x.property) hc⟩) : V = W := by
  apply ContinuousMap.ext
  intro x
  have hxneg : (x : ℝ) < 0 := x.property
  by_cases hxc : (x : ℝ) ≤ c
  · exact htail ⟨(x : ℝ), hxc⟩
  · have hcx : c ≤ (x : ℝ) := (not_le.mp hxc).le
    let f : ℝ → ℝ × ℝ := fun t => V (negativeCut (x : ℝ) hxneg t)
    let g : ℝ → ℝ × ℝ := fun t => W (negativeCut (x : ℝ) hxneg t)
    have hfg : EqOn f g (Icc c (x : ℝ)) := by
      apply weber_state_unique_Icc ν f g
      · exact closed_cut_jets_on_Icc ν (x : ℝ) hxneg V (hV (x : ℝ) hxneg) c
      · exact closed_cut_jets_on_Icc ν (x : ℝ) hxneg W (hW (x : ℝ) hxneg) c
      · simpa only [f, g, negativeCut_of_le (x : ℝ) hxneg hcx] using htail ⟨c, le_rfl⟩
    simpa only [f, g, negativeCut_of_le (x : ℝ) hxneg le_rfl] using
      hfg ⟨hcx, le_rfl⟩

end GiantVortex.PrivateWeberNegativeRayUniqueness

end
