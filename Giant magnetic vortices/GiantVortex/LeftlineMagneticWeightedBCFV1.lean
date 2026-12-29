module

public import GiantVortex.LeftlineMagneticWeightMembershipV1
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual Green position and actual cumulative velocity, divided by
their produced positive continuous weights, are bounded continuous functions.
The compatible actual Green jets are a conclusion of the same construction.
No physical-family definition or prior weighted membership is assumed. -/

public section

open Real Set MeasureTheory
open scoped BoundedContinuousFunction

namespace GiantVortex.LeftlineMagneticWeightedBCFV1

open LeftlineMagneticWeightMembershipV1

/-- The raw forcing comparison produces both actual weighted BCF coordinates,
with the source's factor two for their pointwise SUM, and actual output jets. -/
theorem exists_bcf_green_quotients {Y C M B : ℝ} {h0 r h : ℝ → ℝ}
    (hY : 0 < Y) (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (h0pos : ∀ t ∈ Iic (-Y), 0 < h0 t)
    (hc0 : ContinuousOn h0 (Iic (-Y)))
    (hh0 : IntegrableOn h0 (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * h0 t) (Iic (-Y)))
    (hcr : ContinuousOn r (Iic (-Y))) (hch : ContinuousOn h (Iic (-Y)))
    (hr0 : ∀ t ∈ Iic (-Y), 0 ≤ r t)
    (hr : ∀ t ∈ Iic (-Y), r t ≤ (C / |t|) * h0 t)
    (hh : ∀ t ∈ Iic (-Y), |h t| ≤ M * h0 t + B * r t) :
    ∃ U V : Iic (-Y) →ᵇ ℝ,
      (∀ y : Iic (-Y),
        U y = (∫ t : ℝ in Iic (y : ℝ), ((y : ℝ) - t) * h t) /
          (∫ t : ℝ in Iic (y : ℝ), ((y : ℝ) - t) * h0 t) ∧
        V y = (∫ t : ℝ in Iic (y : ℝ), h t) / (∫ t : ℝ in Iic (y : ℝ), h0 t)) ∧
      ‖U‖ ≤ M + C * B / Y ∧ ‖V‖ ≤ M + C * B / Y ∧
      (∀ y : Iic (-Y), |U y| + |V y| ≤ 2 * (M + C * B / Y)) ∧
      (∀ y ∈ Iic (-Y),
        HasDerivWithinAt (fun x : ℝ => ∫ t : ℝ in Iic x, (x - t) * h t)
          (∫ t : ℝ in Iic y, h t) (Iic (-Y)) y ∧
        HasDerivWithinAt (fun x : ℝ => ∫ t : ℝ in Iic x, h t)
          (h y) (Iic (-Y)) y) := by
  have hi := coupling_and_forcing_moments hY hC hM hB h0pos hh0 hth0 hcr hch hr0 hr hh
  have hpos := green_weights_pos h0pos hh0 hth0
  have hj0 := green_integrable_jets_of_continuousOn hc0 hh0 hth0
  have hj := green_integrable_jets_of_continuousOn hch hi.2.2.1 hi.2.2.2
  let p0 : Iic (-Y) → ℝ := fun y => ∫ t : ℝ in Iic (y : ℝ), ((y : ℝ) - t) * h0 t
  let p1 : Iic (-Y) → ℝ := fun y => ∫ t : ℝ in Iic (y : ℝ), h0 t
  let g0 : Iic (-Y) → ℝ := fun y => ∫ t : ℝ in Iic (y : ℝ), ((y : ℝ) - t) * h t
  let g1 : Iic (-Y) → ℝ := fun y => ∫ t : ℝ in Iic (y : ℝ), h t
  have hp0pos (y : Iic (-Y)) : 0 < p0 y := (hpos y y.property).1
  have hp1pos (y : Iic (-Y)) : 0 < p1 y := (hpos y y.property).2
  have hp0on : ContinuousOn (fun y : ℝ => ∫ t : ℝ in Iic y, (y - t) * h0 t)
      (Iic (-Y)) := fun y hy => (hj0 y hy).2.1.continuousWithinAt
  have hp1on : ContinuousOn (fun y : ℝ => ∫ t : ℝ in Iic y, h0 t)
      (Iic (-Y)) := fun y hy => (hj0 y hy).2.2.continuousWithinAt
  have hg0on : ContinuousOn (fun y : ℝ => ∫ t : ℝ in Iic y, (y - t) * h t)
      (Iic (-Y)) := fun y hy => (hj y hy).2.1.continuousWithinAt
  have hg1on : ContinuousOn (fun y : ℝ => ∫ t : ℝ in Iic y, h t)
      (Iic (-Y)) := fun y hy => (hj y hy).2.2.continuousWithinAt
  have hp0 : Continuous p0 := hp0on.domRestrict
  have hp1 : Continuous p1 := hp1on.domRestrict
  have hg0 : Continuous g0 := hg0on.domRestrict
  have hg1 : Continuous g1 := hg1on.domRestrict
  let u0 : Iic (-Y) → ℝ := fun y => g0 y / p0 y
  let u1 : Iic (-Y) → ℝ := fun y => g1 y / p1 y
  have hu0 : Continuous u0 := hg0.div hp0 (fun y => (hp0pos y).ne')
  have hu1 : Continuous u1 := hg1.div hp1 (fun y => (hp1pos y).ne')
  let N : ℝ := M + C * B / Y
  have hN : 0 ≤ N := add_nonneg hM (div_nonneg (mul_nonneg hC hB) hY.le)
  have hsharp := green_forcing_weight_bounds hY hC hM hB h0pos hh0 hth0 hcr hch hr0 hr hh
  have hnorm (y : Iic (-Y)) : ‖u0 y‖ ≤ N ∧ ‖u1 y‖ ≤ N := by
    have hyneg : (y : ℝ) < 0 := y.property.trans_lt (neg_neg_of_pos hY)
    have hyle : (y : ℝ) ≤ -Y := y.property
    have hYabs : Y ≤ |(y : ℝ)| := by
      rw [abs_of_neg hyneg]
      simpa only [neg_neg] using neg_le_neg hyle
    have hcoeff : M + C * B / |(y : ℝ)| ≤ N :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg hC hB) hY hYabs)
    have hbound := hsharp y y.property
    have hb0 : |g0 y| ≤ N * p0 y := hbound.1.trans
      (mul_le_mul_of_nonneg_right hcoeff (hp0pos y).le)
    have hb1 : |g1 y| ≤ N * p1 y := hbound.2.trans
      (mul_le_mul_of_nonneg_right hcoeff (hp1pos y).le)
    constructor
    · rw [Real.norm_eq_abs]
      dsimp only [u0]
      rw [abs_div, abs_of_pos (hp0pos y)]
      exact (div_le_iff₀ (hp0pos y)).2 hb0
    · rw [Real.norm_eq_abs]
      dsimp only [u1]
      rw [abs_div, abs_of_pos (hp1pos y)]
      exact (div_le_iff₀ (hp1pos y)).2 hb1
  let U : Iic (-Y) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup u0 hu0 N (fun y => (hnorm y).1)
  let V : Iic (-Y) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup u1 hu1 N (fun y => (hnorm y).2)
  have hU : ‖U‖ ≤ N := (BoundedContinuousFunction.norm_le hN).2 (fun y => (hnorm y).1)
  have hV : ‖V‖ ≤ N := (BoundedContinuousFunction.norm_le hN).2 (fun y => (hnorm y).2)
  refine ⟨U, V, ?_, hU, hV, ?_, ?_⟩
  · intro y
    exact ⟨rfl, rfl⟩
  · intro y
    have hb0 := (hnorm y).1
    have hb1 := (hnorm y).2
    rw [Real.norm_eq_abs] at hb0 hb1
    change |u0 y| + |u1 y| ≤ 2 * N
    linarith only [hb0, hb1]
  · intro y hy
    exact (hj y hy).2

end GiantVortex.LeftlineMagneticWeightedBCFV1

end
