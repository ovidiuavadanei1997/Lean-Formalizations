module

public import GiantVortex.TerminalWKBRayTruncation
public import GiantVortex.TerminalWKBCorrection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Ring

/-! Identification of the constructed inward correction and its actual
velocity with the right-ray Volterra integrals. -/

public section
open Set MeasureTheory
open scoped BoundedContinuousFunction
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberVolterra
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator

theorem reflectedResponse_eq_rayValue {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (w : Iic (-L) →ᵇ ℝ) {x : ℝ} (hx : L ≤ x) :
    reflectedResponse p E L w (-x) = rayValue p E (inwardCorrection L w) L x := by
  rw [reflectedResponse_eq_integral hp hp0 hE L hi w (neg_le_neg hx)]
  have hr := integral_comp_neg_Ioi x
    (fun t => reflectedKernel p E L (-x) t * extend (-L) w t)
  rw [← integral_Ici_eq_integral_Ioi] at hr
  rw [← hr]
  apply setIntegral_congr_fun measurableSet_Ici
  intro s hs
  dsimp only
  rw [reflectedKernel, neg_neg, neg_neg,
    causalKernel_eq_terminalKernel (monotone_action hp (fun t => (hp0 t).le) L hs)]
  rfl

theorem inwardSlope_eq_raySlope (p E : ℝ → ℝ) (L : ℝ)
    (w : Iic (-L) →ᵇ ℝ) (x : ℝ) :
    inwardSlope p E L w x = raySlope p E (inwardCorrection L w) L x := by
  have hr : cumulativeMass (weightedPrimitiveInput p E L w) (-x) =
      ∫ s in Ici x, weightedPrimitiveInput p E L w (-s) := by
    simpa only [cumulativeMass, integral_Ici_eq_integral_Ioi] using
      (integral_comp_neg_Ioi x (weightedPrimitiveInput p E L w)).symm
  rw [inwardSlope, reflectedSlope, neg_neg, hr, raySlope]
  calc
    _ = -(2 * p x) * (Real.exp (2 * action p L x) *
        ∫ s in Ici x, weightedPrimitiveInput p E L w (-s)) := by ring
    _ = _ := by
      rw [← integral_const_mul]
      apply congrArg (fun z : ℝ => -(2 * p x) * z)
      apply setIntegral_congr_fun measurableSet_Ici
      intro s _
      dsimp only
      rw [terminalSlopeKernel_factorization]
      simp only [weightedPrimitiveInput, primitiveInput, inwardCorrection, neg_neg]
      ring

theorem continuous_inwardCorrection (L : ℝ) (w : Iic (-L) →ᵇ ℝ) :
    Continuous (inwardCorrection L w) :=
  (continuous_extend (-L) w).comp continuous_neg

theorem inwardCorrection_eq_one_add_rayValue {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (w : Iic (-L) →ᵇ ℝ)
    (hw : ∀ y : Iic (-L), w y = 1 + reflectedResponse p E L w y)
    {x : ℝ} (hx : L ≤ x) :
    inwardCorrection L w x = 1 + rayValue p E (inwardCorrection L w) L x := by
  have he : inwardCorrection L w x = w ⟨-x, neg_le_neg hx⟩ := by
    simp only [inwardCorrection, PrivateVolterraOperator.extend, min_eq_left (neg_le_neg hx)]
  exact he.trans ((hw ⟨-x, neg_le_neg hx⟩).trans
    (congrArg (fun z : ℝ => 1 + z) (reflectedResponse_eq_rayValue hp hp0 hE L hi w hx)))

theorem derivWithin_inwardCorrection_eq_raySlope {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (w : Iic (-L) →ᵇ ℝ)
    (hw : ∀ y : Iic (-L), w y = 1 + reflectedResponse p E L w y)
    {x : ℝ} (hx : L ≤ x) :
    derivWithin (inwardCorrection L w) (Ici L) x =
      raySlope p E (inwardCorrection L w) L x := by
  exact ((hasDerivWithinAt_inwardCorrection hp hp0 hE L hi w hw hx).derivWithin
    (uniqueDiffOn_Ici L x hx)).trans (inwardSlope_eq_raySlope p E L w x)

end GiantVortex.TerminalWKB
end
