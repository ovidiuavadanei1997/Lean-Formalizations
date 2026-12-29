module

public import GiantVortex.TerminalWKBDerivatives
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Closed-ray regularity of the terminal response from its actual derivatives. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
open GiantVortex.FiniteWeber
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator PrivateVolterraMassRegularity

private theorem contDiffOn_one_of_jet {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {f df : ℝ → ℝ} (hd : ∀ x ∈ s, HasDerivWithinAt f (df x) s x)
    (hc : ContinuousOn df s) : ContDiffOn ℝ 1 f s := by
  exact (contDiffOn_one_iff_derivWithin hs).2
    ⟨fun x hx => (hd x hx).differentiableWithinAt,
      hc.congr (fun x hx => (hd x hx).derivWithin (hs x hx))⟩

theorem contDiffOn_cumulativeMass {h : ℝ → ℝ} {c : ℝ}
    (hc : Continuous h) (hi : IntegrableOn h (Iic c)) :
    ContDiffOn ℝ 1 (cumulativeMass h) (Iic c) := by
  exact contDiffOn_one_of_jet (uniqueDiffOn_Iic c)
    (fun _ hx => cumulativeMass_hasDerivWithinAt hc hi hx) hc.continuousOn

theorem contDiffOn_reflectedAction {p : ℝ → ℝ} (hp : Continuous p) (L : ℝ) :
    ContDiffOn ℝ 1 (fun x => action p L (-x)) (Iic (-L)) := by
  exact contDiffOn_one_of_jet (uniqueDiffOn_Iic (-L))
    (fun x _ => ((hp.integral_hasStrictDerivAt L (-x)).hasDerivAt.comp x
      (hasDerivAt_id x).neg).hasDerivWithinAt)
    (((hp.comp continuous_neg).mul continuous_const).continuousOn)

theorem contDiffOn_reflectedSlope {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (hp1 : ContDiffOn ℝ 1 (fun x => p (-x)) (Iic (-L)))
    (w : Iic (-L) →ᵇ ℝ) : ContDiffOn ℝ 1 (reflectedSlope p E L w) (Iic (-L)) := by
  exact ((contDiffOn_const.mul hp1).mul
    (contDiffOn_const.mul (contDiffOn_reflectedAction hp L)).exp).mul
    (contDiffOn_cumulativeMass
      (continuous_weightedPrimitiveInput hp (fun s => (hp0 s).ne') hE L w)
      (integrableOn_weightedPrimitiveInput hp hp0 hE L hi w))

theorem contDiffOn_reflectedResponse {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (hp1 : ContDiffOn ℝ 1 (fun x => p (-x)) (Iic (-L)))
    (w : Iic (-L) →ᵇ ℝ) : ContDiffOn ℝ 2 (reflectedResponse p E L w) (Iic (-L)) := by
  exact (contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Iic (-L))).2
    ⟨fun x hx => (hasDerivWithinAt_reflectedResponse hp hp0 hE L hi w hx).differentiableWithinAt,
      by simp,
      (contDiffOn_reflectedSlope hp hp0 hE L hi hp1 w).congr (fun x hx =>
        (hasDerivWithinAt_reflectedResponse hp hp0 hE L hi w hx).derivWithin
          (uniqueDiffOn_Iic (-L) x hx))⟩

theorem extend_eq_one_add_response {p E : ℝ → ℝ} {L : ℝ} (w : Iic (-L) →ᵇ ℝ)
    (hw : ∀ x : Iic (-L), w x = 1 + reflectedResponse p E L w x)
    {x : ℝ} (hx : x ≤ -L) : extend (-L) w x = 1 + reflectedResponse p E L w x := by
  simpa only [PrivateVolterraOperator.extend, min_eq_left hx] using hw ⟨x, hx⟩

theorem hasDerivWithinAt_extend {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L))) (w : Iic (-L) →ᵇ ℝ)
    (hw : ∀ x : Iic (-L), w x = 1 + reflectedResponse p E L w x)
    {x : ℝ} (hx : x ≤ -L) :
    HasDerivWithinAt (extend (-L) w) (reflectedSlope p E L w x) (Iic (-L)) x := by
  exact ((hasDerivWithinAt_reflectedResponse hp hp0 hE L hi w hx).const_add 1).congr
    (fun _ hy => extend_eq_one_add_response w hw hy) (extend_eq_one_add_response w hw hx)

theorem contDiffOn_extend {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (hp1 : ContDiffOn ℝ 1 (fun x => p (-x)) (Iic (-L))) (w : Iic (-L) →ᵇ ℝ)
    (hw : ∀ x : Iic (-L), w x = 1 + reflectedResponse p E L w x) :
    ContDiffOn ℝ 2 (extend (-L) w) (Iic (-L)) := by
  exact (contDiffOn_const.add (contDiffOn_reflectedResponse hp hp0 hE L hi hp1 w)).congr
    (fun _ hx => extend_eq_one_add_response w hw hx)

end GiantVortex.TerminalWKB
end
