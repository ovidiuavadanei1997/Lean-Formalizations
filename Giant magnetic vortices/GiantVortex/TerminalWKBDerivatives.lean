module

public import GiantVortex.TerminalWKBResponse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Actual first derivatives of the half-line response, including its closed endpoint. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
open GiantVortex.FiniteWeber
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator PrivateVolterraMassRegularity

@[expose] noncomputable def reflectedSlope (p E : ℝ → ℝ) (L : ℝ)
    (w : Iic (-L) →ᵇ ℝ) (x : ℝ) : ℝ :=
  (2 * p (-x)) * exp (2 * action p L (-x)) *
    cumulativeMass (weightedPrimitiveInput p E L w) x

theorem hasDerivWithinAt_reflectedResponse {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (w : Iic (-L) →ᵇ ℝ) {x : ℝ} (hx : x ≤ -L) :
    HasDerivWithinAt (reflectedResponse p E L w)
      (reflectedSlope p E L w x) (Iic (-L)) x := by
  apply ((cumulativeMass_hasDerivWithinAt
    (continuous_primitiveInput hp (fun s => (hp0 s).ne') hE L w)
    (integrableOn_primitiveInput hp hp0 hE L hi w) hx).sub
    (((((hp.integral_hasStrictDerivAt L (-x)).hasDerivAt.comp x
      (hasDerivAt_id x).neg).const_mul 2).exp.hasDerivWithinAt).mul
      (cumulativeMass_hasDerivWithinAt
        (continuous_weightedPrimitiveInput hp (fun s => (hp0 s).ne') hE L w)
        (integrableOn_weightedPrimitiveInput hp hp0 hE L hi w) hx))).congr_deriv
  have hex : exp (2 * action p L (-x)) * exp (-2 * action p L (-x)) = 1 := by
    rw [neg_mul, exp_neg, mul_inv_cancel₀ (exp_ne_zero _)]
  dsimp only [reflectedSlope, weightedPrimitiveInput, Function.comp_apply, action] at hex ⊢
  linear_combination -(primitiveInput p E L w x) * hex

theorem hasDerivWithinAt_reflectedSlope {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (w : Iic (-L) →ᵇ ℝ) {x pr : ℝ} (hx : x ≤ -L)
    (hpx : HasDerivWithinAt (fun t => p (-t)) pr (Iic (-L)) x) :
    HasDerivWithinAt (reflectedSlope p E L w)
      (E (-x) * extend (-L) w x + (pr / p (-x) - 2 * p (-x)) *
        reflectedSlope p E L w x) (Iic (-L)) x := by
  apply (((hpx.const_mul 2).mul
    ((((hp.integral_hasStrictDerivAt L (-x)).hasDerivAt.comp x
      (hasDerivAt_id x).neg).const_mul 2).exp.hasDerivWithinAt)).mul
    (cumulativeMass_hasDerivWithinAt
      (continuous_weightedPrimitiveInput hp (fun s => (hp0 s).ne') hE L w)
      (integrableOn_weightedPrimitiveInput hp hp0 hE L hi w) hx)).congr_deriv
  dsimp only [reflectedSlope, weightedPrimitiveInput, primitiveInput,
    Function.comp_apply, action, Pi.mul_apply]
  simp only [neg_mul, exp_neg]
  field_simp [(hp0 (-x)).ne']
  ring

end GiantVortex.TerminalWKB
end
