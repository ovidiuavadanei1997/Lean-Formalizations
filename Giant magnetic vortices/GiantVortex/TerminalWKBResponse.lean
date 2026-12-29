module

public import GiantVortex.TerminalWKBPrimitives
public import GiantVortex.PrivateVolterraMassRegularity
import Mathlib.Tactic.Ring

/-! The literal terminal response as a difference of two improper primitives. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberVolterra
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator PrivateVolterraMassRegularity

@[expose] noncomputable def reflectedResponse (p E : ℝ → ℝ) (L : ℝ)
    (w : Iic (-L) →ᵇ ℝ) (x : ℝ) : ℝ :=
  cumulativeMass (primitiveInput p E L w) x -
    exp (2 * action p L (-x)) * cumulativeMass (weightedPrimitiveInput p E L w) x

theorem reflected_integrand_factorization {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 ≤ p s) (L : ℝ) (w : Iic (-L) →ᵇ ℝ)
    {x t : ℝ} (ht : t ≤ x) :
    reflectedKernel p E L x t * extend (-L) w t =
      primitiveInput p E L w t -
        exp (2 * action p L (-x)) * weightedPrimitiveInput p E L w t := by
  rw [reflectedKernel,
    causalKernel_eq_terminalKernel (monotone_action hp hp0 L (neg_le_neg ht)),
    terminalKernel_factorization]
  simp only [weightedPrimitiveInput, primitiveInput]
  ring

theorem reflectedResponse_eq_integral {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (w : Iic (-L) →ᵇ ℝ) {x : ℝ} (hx : x ≤ -L) :
    reflectedResponse p E L w x =
      ∫ t in Iic x, reflectedKernel p E L x t * extend (-L) w t := by
  rw [reflectedResponse, cumulativeMass, cumulativeMass,
    ← integral_const_mul,
    ← integral_sub
      ((integrableOn_primitiveInput hp hp0 hE L hi w).mono_set (Iic_subset_Iic.mpr hx))
      (((integrableOn_weightedPrimitiveInput hp hp0 hE L hi w).mono_set
        (Iic_subset_Iic.mpr hx)).const_mul _)]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun t ht =>
    (reflected_integrand_factorization hp (fun s => (hp0 s).le) L w ht).symm)

theorem reflected_fixedPoint_eq_response {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (w : Iic (-L) →ᵇ ℝ)
    (hw : w = 1 + operator
      (continuous_reflectedKernel hp (fun s => (hp0 s).ne') hE L) hi
      (fun x _ t _ => (Real.norm_eq_abs _).trans_le (abs_reflectedKernel_le (hp0 (-t)))) w)
    (x : Iic (-L)) : w x = 1 + reflectedResponse p E L w x := by
  exact (reflected_fixedPoint_eq_integral hp hp0 hE L hi w hw x).trans
    (congrArg (fun z : ℝ => 1 + z)
      (reflectedResponse_eq_integral hp hp0 hE L hi w x.property).symm)

end GiantVortex.TerminalWKB
end
