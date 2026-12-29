module

public import GiantVortex.TerminalWKBVolterra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Integrability and two-primitive factorization of the terminal WKB
response. These estimates apply to every bounded continuous input. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
open GiantVortex.FiniteWeber
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator

@[expose] noncomputable def primitiveInput (p E : ℝ → ℝ) (L : ℝ)
    (w : Iic (-L) →ᵇ ℝ) (t : ℝ) : ℝ :=
  (E (-t) / (2 * p (-t))) * extend (-L) w t

theorem continuous_primitiveInput {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, p s ≠ 0) (hE : Continuous E) (L : ℝ) (w : Iic (-L) →ᵇ ℝ) :
    Continuous (primitiveInput p E L w) := by
  exact ((hE.comp continuous_neg).div (continuous_const.mul (hp.comp continuous_neg))
    (fun t => mul_ne_zero (ne_of_gt zero_lt_two) (hp0 (-t)))).mul (continuous_extend (-L) w)

theorem norm_primitiveInput_le {p E : ℝ → ℝ} (hp0 : ∀ s, 0 < p s)
    (L : ℝ) (w : Iic (-L) →ᵇ ℝ) (t : ℝ) :
    ‖primitiveInput p E L w t‖ ≤ reflectedDensity p E t * ‖w‖ := by
  simpa only [primitiveInput, reflectedDensity, norm_mul, norm_div, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two), abs_of_pos (hp0 (-t))] using
    mul_le_mul_of_nonneg_left (norm_extend_le (-L) w t)
      (div_nonneg (abs_nonneg (E (-t))) (mul_pos zero_lt_two (hp0 (-t))).le)

theorem integrableOn_primitiveInput {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L))) (w : Iic (-L) →ᵇ ℝ) :
    IntegrableOn (primitiveInput p E L w) (Iic (-L)) := by
  exact (hi.mul_const ‖w‖).mono'
    (continuous_primitiveInput hp (fun s => (hp0 s).ne') hE L w).aestronglyMeasurable
    (ae_of_all _ (norm_primitiveInput_le hp0 L w))

@[expose] noncomputable def weightedPrimitiveInput (p E : ℝ → ℝ) (L : ℝ)
    (w : Iic (-L) →ᵇ ℝ) (t : ℝ) : ℝ :=
  exp (-2 * action p L (-t)) * primitiveInput p E L w t

theorem continuous_weightedPrimitiveInput {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, p s ≠ 0) (hE : Continuous E) (L : ℝ) (w : Iic (-L) →ᵇ ℝ) :
    Continuous (weightedPrimitiveInput p E L w) := by
  exact (continuous_exp.comp (continuous_const.mul
    ((continuous_iff_continuousAt.mpr fun x =>
      (hp.integral_hasStrictDerivAt L x).hasDerivAt.continuousAt).comp continuous_neg))).mul
    (continuous_primitiveInput hp hp0 hE L w)

theorem exp_neg_action_le_one {p : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 ≤ p s) (L : ℝ) {t : ℝ} (ht : t ≤ -L) :
    exp (-2 * action p L (-t)) ≤ 1 := by
  have hS : 0 ≤ action p L (-t) := by
    simpa only [action, intervalIntegral.integral_same] using
      monotone_action hp hp0 L (show L ≤ -t by linarith)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hS)

theorem integrableOn_weightedPrimitiveInput {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L))) (w : Iic (-L) →ᵇ ℝ) :
    IntegrableOn (weightedPrimitiveInput p E L w) (Iic (-L)) := by
  refine (integrableOn_primitiveInput hp hp0 hE L hi w).norm.mono'
    (continuous_weightedPrimitiveInput hp (fun s => (hp0 s).ne') hE L w).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Iic).mono fun t ht => by
    simpa only [weightedPrimitiveInput, norm_mul, Real.norm_eq_abs,
      abs_of_pos (exp_pos _), one_mul] using
      mul_le_mul_of_nonneg_right (exp_neg_action_le_one hp (fun s => (hp0 s).le) L ht)
        (abs_nonneg (primitiveInput p E L w t))

end GiantVortex.TerminalWKB
end
