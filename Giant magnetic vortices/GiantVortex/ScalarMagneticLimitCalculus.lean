module

public import GiantVortex.FiniteWeberVolterraFTC
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Literal finite and zero-extended half-line calculus for the scalar limiting response. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ScalarMagneticLimitCalculus

@[expose] def response (T : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in x..T, (s - x) * F s

@[expose] def responseJet (T : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(∫ s in x..T, F s)

/-- Zero extension includes the original endpoint value at `T`. -/
theorem zeroExtension_integrand_eq_indicator (T x : ℝ) (F : ℝ → ℝ) :
    (fun s => (s - x) * (if s ≤ T then F s else 0)) =
      (Iic T).indicator (fun s => (s - x) * F s) := by
  funext s
  simp only [Set.indicator, mem_Iic, mul_ite, mul_zero]

theorem halfline_integral_eq_response {T x : ℝ} (hxT : x ≤ T) (F : ℝ → ℝ) :
    (∫ s in Ici x, (s - x) * (if s ≤ T then F s else 0)) = response T F x := by
  rw [zeroExtension_integrand_eq_indicator, setIntegral_indicator measurableSet_Iic,
    Ici_inter_Iic, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxT]
  rfl

theorem integrableOn_zeroExtension (T x : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    IntegrableOn (fun s => (s - x) * (if s ≤ T then F s else 0)) (Ici x) := by
  rw [zeroExtension_integrand_eq_indicator,
    integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet, Iic_inter_Ici]
  exact ((continuous_id.sub continuous_const).mul hF).integrableOn_Icc

theorem response_eq_moments (T x : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    response T F x = (∫ s in x..T, s * F s) - x * (∫ s in x..T, F s) := by
  simp_rw [response, sub_mul]
  rw [intervalIntegral.integral_sub (f := fun s => s * F s) (g := fun s => x * F s)
    ((continuous_id.mul hF).intervalIntegrable x T)
    ((hF.const_mul x).intervalIntegrable x T), intervalIntegral.integral_const_mul]

theorem hasDerivWithinAt_response {K T x : ℝ} {F : ℝ → ℝ}
    (hF : Continuous F) (hx : x ∈ Icc K T) :
    HasDerivWithinAt (response T F) (responseJet T F x) (Icc K T) x := by
  have hi := FiniteWeberVolterra.primitive_hasDerivWithinAt_left hF.continuousOn hx
  have hj := FiniteWeberVolterra.primitive_hasDerivWithinAt_left (f := fun s => s * F s)
    (continuous_id.mul hF).continuousOn hx
  refine (show HasDerivWithinAt (fun y => (∫ s in y..T, s * F s) - y * (∫ s in y..T, F s))
      (responseJet T F x) (Icc K T) x from ?_).congr
    (fun y _ => response_eq_moments T y hF) (response_eq_moments T x hF)
  apply (hj.sub ((hasDerivWithinAt_id x (Icc K T)).mul hi)).congr_deriv
  simp only [responseJet, id_eq, one_mul]
  ring

theorem hasDerivWithinAt_responseJet {K T x : ℝ} {F : ℝ → ℝ}
    (hF : Continuous F) (hx : x ∈ Icc K T) :
    HasDerivWithinAt (responseJet T F) (F x) (Icc K T) x :=
  (FiniteWeberVolterra.primitive_hasDerivWithinAt_left hF.continuousOn hx).neg.congr_deriv (neg_neg _)

theorem continuousOn_response {K T : ℝ} {F : ℝ → ℝ} (hF : Continuous F) :
    ContinuousOn (response T F) (Icc K T) :=
  fun _ hx => (hasDerivWithinAt_response hF hx).continuousWithinAt

theorem continuousOn_responseJet {K T : ℝ} {F : ℝ → ℝ} (hF : Continuous F) :
    ContinuousOn (responseJet T F) (Icc K T) :=
  fun _ hx => (hasDerivWithinAt_responseJet hF hx).continuousWithinAt

theorem response_terminal (T : ℝ) (F : ℝ → ℝ) : response T F T = 0 := by
  simp only [response, intervalIntegral.integral_same]

theorem responseJet_terminal (T : ℝ) (F : ℝ → ℝ) : responseJet T F T = 0 := by
  simp only [responseJet, intervalIntegral.integral_same, neg_zero]

end GiantVortex.ScalarMagneticLimitCalculus
end
