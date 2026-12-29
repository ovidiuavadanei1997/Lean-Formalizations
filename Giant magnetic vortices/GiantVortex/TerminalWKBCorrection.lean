module

public import GiantVortex.TerminalWKBRegularity
public import GiantVortex.PrivateRawRayQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The constructed correction in the manuscript's inward coordinate. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator

@[expose] noncomputable def inwardCorrection (L : ℝ) (w : Iic (-L) →ᵇ ℝ) (η : ℝ) : ℝ :=
  extend (-L) w (-η)

@[expose] noncomputable def inwardSlope (p E : ℝ → ℝ) (L : ℝ)
    (w : Iic (-L) →ᵇ ℝ) (η : ℝ) : ℝ :=
  -reflectedSlope p E L w (-η)

theorem inwardCorrection_tendsto_one {L : ℝ} (w : Iic (-L) →ᵇ ℝ)
    (hw : Tendsto w (comap (fun x : Iic (-L) => (x : ℝ)) atBot) (𝓝 1)) :
    Tendsto (inwardCorrection L w) atTop (𝓝 1) := by
  exact (hw.comp (PrivateRawRayQuotient.clamp_tendsto_atBot (-L))).comp tendsto_neg_atTop_atBot

theorem contDiffOn_inwardCorrection {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (hp1 : ContDiffOn ℝ 1 (fun x => p (-x)) (Iic (-L))) (w : Iic (-L) →ᵇ ℝ)
    (hw : ∀ x : Iic (-L), w x = 1 + reflectedResponse p E L w x) :
    ContDiffOn ℝ 2 (inwardCorrection L w) (Ici L) := by
  exact (contDiffOn_extend hp hp0 hE L hi hp1 w hw).comp contDiffOn_id.neg
    (fun _ hx => neg_le_neg hx)

theorem hasDerivWithinAt_inwardCorrection {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L))) (w : Iic (-L) →ᵇ ℝ)
    (hw : ∀ x : Iic (-L), w x = 1 + reflectedResponse p E L w x)
    {η : ℝ} (hη : L ≤ η) :
    HasDerivWithinAt (inwardCorrection L w) (inwardSlope p E L w η) (Ici L) η := by
  change HasDerivWithinAt (fun x => extend (-L) w (-x))
    (-reflectedSlope p E L w (-η)) (Ici L) η
  simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using
    (hasDerivWithinAt_extend hp hp0 hE L hi w hw (neg_le_neg hη)).comp η
      (hasDerivWithinAt_id η (Ici L)).neg (fun _ hx => neg_le_neg hx)

theorem hasDerivWithinAt_inwardSlope {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L))) (w : Iic (-L) →ᵇ ℝ)
    {η pη : ℝ} (hη : L ≤ η) (hpd : HasDerivWithinAt p pη (Ici L) η) :
    HasDerivWithinAt (inwardSlope p E L w)
      (E η * inwardCorrection L w η + (2 * p η + pη / p η) * inwardSlope p E L w η)
      (Ici L) η := by
  have hpr : HasDerivWithinAt (fun t => p (-t)) (-pη) (Iic (-L)) (-η) := by
    simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using
      (show HasDerivWithinAt p pη (Ici L) (-(-η)) by simpa only [neg_neg] using hpd).comp
        (-η) (hasDerivWithinAt_id (-η) (Iic (-L))).neg
        (fun t ht => show L ≤ -t by simpa only [neg_neg] using neg_le_neg ht)
  apply (((hasDerivWithinAt_reflectedSlope hp hp0 hE L hi w (neg_le_neg hη) hpr).comp η
    (hasDerivWithinAt_id η (Ici L)).neg (fun _ hx => neg_le_neg hx)).neg).congr_deriv
  simp only [inwardCorrection, inwardSlope, neg_neg, neg_div, mul_neg, mul_one]
  ring

theorem inwardCorrection_equation {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (hp1 : DifferentiableOn ℝ p (Ici L)) (w : Iic (-L) →ᵇ ℝ)
    (hw : ∀ x : Iic (-L), w x = 1 + reflectedResponse p E L w x)
    {η : ℝ} (hη : L ≤ η) :
    derivWithin (derivWithin (inwardCorrection L w) (Ici L)) (Ici L) η =
      E η * inwardCorrection L w η +
        (2 * p η + derivWithin p (Ici L) η / p η) *
          derivWithin (inwardCorrection L w) (Ici L) η := by
  have hd : EqOn (derivWithin (inwardCorrection L w) (Ici L))
      (inwardSlope p E L w) (Ici L) := fun y hy =>
    (hasDerivWithinAt_inwardCorrection hp hp0 hE L hi w hw hy).derivWithin
      (uniqueDiffOn_Ici L y hy)
  simpa only [hd hη] using (derivWithin_congr hd (hd hη)).trans
    ((hasDerivWithinAt_inwardSlope hp hp0 hE L hi w hη (hp1 η hη).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici L η hη))

end GiantVortex.TerminalWKB
end
