module

public import GiantVortex.ContinuousIntervalGaugeResponse
public import GiantVortex.ScalarMagneticLimitCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The literal limiting magnetic integral as an intrinsic interval operator. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ContinuousIntervalMagneticLimit
open IntervalC1

@[expose] def jet {K T : ℝ} (hKT : K < T) (F : C(Icc K T, ℝ)) : Jet K T :=
  ofFunctions (ScalarMagneticLimitCalculus.response T (IccExtend hKT.le F))
    (ScalarMagneticLimitCalculus.responseJet T (IccExtend hKT.le F))
    (ScalarMagneticLimitCalculus.continuousOn_response F.continuous.Icc_extend')
    (ScalarMagneticLimitCalculus.continuousOn_responseJet F.continuous.Icc_extend')
    (fun _ hx => ScalarMagneticLimitCalculus.hasDerivWithinAt_response F.continuous.Icc_extend' hx)

theorem intervalIntegrable_integrand {T x : ℝ} {F : ℝ → ℝ} (hF : Continuous F) :
    IntervalIntegrable (fun s => (s - x) * F s) volume x T :=
  ((continuous_id.sub continuous_const).mul hF).intervalIntegrable x T

theorem jet_add {K T : ℝ} (hKT : K < T) (F G : C(Icc K T, ℝ)) :
    jet hKT (F + G) = jet hKT F + jet hKT G := by
  apply IntervalC1.ext_value hKT
  intro x
  change (∫ s in (x : ℝ)..T, (s - x) * (IccExtend hKT.le F s + IccExtend hKT.le G s)) =
    (∫ s in (x : ℝ)..T, (s - x) * IccExtend hKT.le F s) +
    (∫ s in (x : ℝ)..T, (s - x) * IccExtend hKT.le G s)
  simp only [mul_add, intervalIntegral.integral_add
    (intervalIntegrable_integrand F.continuous.Icc_extend')
    (intervalIntegrable_integrand G.continuous.Icc_extend')]

theorem jet_smul {K T : ℝ} (hKT : K < T) (c : ℝ) (F : C(Icc K T, ℝ)) :
    jet hKT (c • F) = c • jet hKT F := by
  refine IntervalC1.ext_value hKT (fun x => ?_)
  change (∫ s in (x : ℝ)..T, (s - x) * (c * IccExtend hKT.le F s)) =
    c * (∫ s in (x : ℝ)..T, (s - x) * IccExtend hKT.le F s)
  simp only [mul_left_comm _ c, intervalIntegral.integral_const_mul]

@[expose] def linearMap {K T : ℝ} (hKT : K < T) : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T where
  toFun := jet hKT
  map_add' := jet_add hKT
  map_smul' := jet_smul hKT

theorem value_linearMap {K T : ℝ} (hKT : K < T) (F : C(Icc K T, ℝ)) (x : Icc K T) :
    value (linearMap hKT F) x = ∫ s in (x : ℝ)..T, (s - x) * IccExtend hKT.le F s := rfl

theorem velocity_linearMap {K T : ℝ} (hKT : K < T) (F : C(Icc K T, ℝ)) (x : Icc K T) :
    velocity (linearMap hKT F) x = -(∫ s in (x : ℝ)..T, IccExtend hKT.le F s) := rfl

theorem value_terminal {K T : ℝ} (hKT : K < T) (F : C(Icc K T, ℝ)) :
    value (linearMap hKT F) ⟨T, ⟨hKT.le, le_rfl⟩⟩ = 0 :=
  ScalarMagneticLimitCalculus.response_terminal T (IccExtend hKT.le F)

theorem velocity_terminal {K T : ℝ} (hKT : K < T) (F : C(Icc K T, ℝ)) :
    velocity (linearMap hKT F) ⟨T, ⟨hKT.le, le_rfl⟩⟩ = 0 :=
  ScalarMagneticLimitCalculus.responseJet_terminal T (IccExtend hKT.le F)

theorem hasDerivWithinAt_value {K T : ℝ} (hKT : K < T)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    HasDerivWithinAt (IccExtend hKT.le (value (linearMap hKT F)))
      (velocity (linearMap hKT F) x) (Icc K T) (x : ℝ) :=
  hasDerivWithinAt_IccExtend_value hKT.le (linearMap hKT F) x

theorem hasDerivWithinAt_velocity {K T : ℝ} (hKT : K < T)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    HasDerivWithinAt (IccExtend hKT.le (velocity (linearMap hKT F))) (F x) (Icc K T) (x : ℝ) :=
  ((ScalarMagneticLimitCalculus.hasDerivWithinAt_responseJet
      F.continuous.Icc_extend' x.property).congr_of_mem
    (f₁ := IccExtend hKT.le (velocity (linearMap hKT F)))
    (fun _ hy => IccExtend_of_mem hKT.le (velocity (linearMap hKT F)) hy) x.property).congr_deriv
      (IccExtend_of_mem hKT.le F x.property)

theorem value_eq_halfline {K T : ℝ} (hKT : K < T) (F : C(Icc K T, ℝ)) (x : Icc K T) :
    value (linearMap hKT F) x =
      ∫ s in Ici (x : ℝ), (s - x) * (if s ≤ T then IccExtend hKT.le F s else 0) :=
  (ScalarMagneticLimitCalculus.halfline_integral_eq_response x.property.2 (IccExtend hKT.le F)).symm

theorem integrableOn_halfline {K T : ℝ} (hKT : K < T)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    IntegrableOn (fun s => (s - x) * (if s ≤ T then IccExtend hKT.le F s else 0)) (Ici (x : ℝ)) :=
  ScalarMagneticLimitCalculus.integrableOn_zeroExtension T x F.continuous.Icc_extend'

theorem zeroExtension_terminal {K T : ℝ} (hKT : K < T) (F : C(Icc K T, ℝ)) :
    (if T ≤ T then IccExtend hKT.le F T else 0) = F ⟨T, ⟨hKT.le, le_rfl⟩⟩ := by
  simpa only [le_refl, ite_true] using IccExtend_of_mem hKT.le F ⟨hKT.le, le_rfl⟩

theorem value_gauge_sub_limit {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    value (ContinuousIntervalGaugeResponse.linearMap hKT hTR F) x - value (linearMap hKT F) x =
      ∫ s in (x : ℝ)..T, -((s - x) ^ 2 / (2 * (R - x))) * IccExtend hKT.le F s := by
  rw [ContinuousIntervalGaugeResponse.value_linearMap, value_linearMap,
    ← intervalIntegral.integral_sub
      (ContinuousIntervalGaugeResponse.intervalIntegrable_integrand (R := R) F.continuous.Icc_extend')
      (intervalIntegrable_integrand F.continuous.Icc_extend')]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  ring

theorem velocity_difference_kernel_eq (R x s : ℝ) (hne : R - x ≠ 0) :
    (s - x) / (R - x) - (s - x) ^ 2 / (2 * (R - x) ^ 2) =
      1 / 2 - (R - s) ^ 2 / (2 * (R - x) ^ 2) := by
  field_simp
  ring

theorem velocity_gauge_sub_limit {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    velocity (ContinuousIntervalGaugeResponse.linearMap hKT hTR F) x - velocity (linearMap hKT F) x =
      ∫ s in (x : ℝ)..T, ((s - x) / (R - x) - (s - x) ^ 2 / (2 * (R - x) ^ 2)) *
        IccExtend hKT.le F s := by
  have hne : R - x ≠ 0 := ne_of_gt (sub_pos.mpr (lt_of_le_of_lt x.property.2 hTR))
  have hi : IntervalIntegrable (IccExtend hKT.le F) volume (x : ℝ) T :=
    F.continuous.Icc_extend'.intervalIntegrable x T
  have hj : IntervalIntegrable (fun s => (R - s) ^ 2 * IccExtend hKT.le F s) volume (x : ℝ) T :=
    (((continuous_const.sub continuous_id).pow 2).mul F.continuous.Icc_extend').intervalIntegrable x T
  simp_rw [velocity_difference_kernel_eq R x _ hne, sub_mul, div_mul_eq_mul_div, one_mul]
  rw [ContinuousIntervalGaugeResponse.velocity_linearMap, velocity_linearMap,
    intervalIntegral.integral_sub (hi.div_const 2) (hj.div_const (2 * (R - x) ^ 2)),
    intervalIntegral.integral_div, intervalIntegral.integral_div]
  ring

end GiantVortex.ContinuousIntervalMagneticLimit
end
