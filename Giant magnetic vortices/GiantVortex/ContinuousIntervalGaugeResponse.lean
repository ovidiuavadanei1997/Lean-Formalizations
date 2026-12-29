module

public import GiantVortex.IntervalJetCalculus
public import GiantVortex.ScalarGaugeGreenCalculus

/-! The literal scalar gauge response as an intrinsic continuous interval jet. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ContinuousIntervalGaugeResponse
open IntervalC1

/-- Integrate a continuous forcing and retain its intrinsic first jet. -/
@[expose] def jet {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (F : C(Icc K T, ℝ)) : Jet K T :=
  ofFunctions (ScalarGaugeGreenCalculus.response R T (IccExtend hKT.le F))
    (ScalarGaugeGreenCalculus.responseJet R T (IccExtend hKT.le F))
    (ScalarGaugeGreenCalculus.continuousOn_response hTR F.continuous.Icc_extend'.continuousOn)
    (ScalarGaugeGreenCalculus.continuousOn_responseJet hTR F.continuous.Icc_extend'.continuousOn)
    (fun _ hx => ScalarGaugeGreenCalculus.hasDerivWithinAt_response hTR
      F.continuous.Icc_extend'.continuousOn hx)

theorem value_jet {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    value (jet hKT hTR F) x = ScalarGaugeGreenCalculus.response R T (IccExtend hKT.le F) x := rfl

theorem velocity_jet {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    velocity (jet hKT hTR F) x =
      ScalarGaugeGreenCalculus.responseJet R T (IccExtend hKT.le F) x := rfl

theorem intervalIntegrable_integrand {R T x : ℝ} {F : ℝ → ℝ} (hF : Continuous F) :
    IntervalIntegrable
      (fun s => ((s - x) - (s - x) ^ 2 / (2 * (R - x))) * F s) volume x T :=
  (((continuous_id.sub continuous_const).sub
    (((continuous_id.sub continuous_const).pow 2).div_const (2 * (R - x)))).mul hF).intervalIntegrable x T

theorem jet_add {K T R : ℝ} (hKT : K < T) (hTR : T < R) (F G : C(Icc K T, ℝ)) :
    jet hKT hTR (F + G) = jet hKT hTR F + jet hKT hTR G := by
  apply IntervalC1.ext_value hKT
  intro x
  change (∫ s in (x : ℝ)..T, ((s - x) - (s - x) ^ 2 / (2 * (R - x))) *
      (IccExtend hKT.le F s + IccExtend hKT.le G s)) =
    (∫ s in (x : ℝ)..T, ((s - x) - (s - x) ^ 2 / (2 * (R - x))) * IccExtend hKT.le F s) +
    (∫ s in (x : ℝ)..T, ((s - x) - (s - x) ^ 2 / (2 * (R - x))) * IccExtend hKT.le G s)
  simp only [mul_add, intervalIntegral.integral_add
    (intervalIntegrable_integrand (R := R) F.continuous.Icc_extend')
    (intervalIntegrable_integrand (R := R) G.continuous.Icc_extend')]

theorem jet_smul {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (c : ℝ) (F : C(Icc K T, ℝ)) : jet hKT hTR (c • F) = c • jet hKT hTR F := by
  apply IntervalC1.ext_value hKT
  intro x
  change (∫ s in (x : ℝ)..T, ((s - x) - (s - x) ^ 2 / (2 * (R - x))) *
      (c * IccExtend hKT.le F s)) =
    c * (∫ s in (x : ℝ)..T, ((s - x) - (s - x) ^ 2 / (2 * (R - x))) * IccExtend hKT.le F s)
  simp only [mul_left_comm _ c, intervalIntegral.integral_const_mul]

/-- The literal gauge integral is linear in its continuous forcing. -/
@[expose] def linearMap {K T R : ℝ} (hKT : K < T) (hTR : T < R) :
    C(Icc K T, ℝ) →ₗ[ℝ] Jet K T where
  toFun := jet hKT hTR
  map_add' := jet_add hKT hTR
  map_smul' := jet_smul hKT hTR

theorem value_linearMap {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    value (linearMap hKT hTR F) x =
      ∫ s in (x : ℝ)..T, ((s - x) - (s - x) ^ 2 / (2 * (R - x))) * IccExtend hKT.le F s := rfl

theorem velocity_linearMap {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    velocity (linearMap hKT hTR F) x =
      -(∫ s in (x : ℝ)..T, IccExtend hKT.le F s) / 2 -
      (∫ s in (x : ℝ)..T, (R - s) ^ 2 * IccExtend hKT.le F s) / (2 * (R - x) ^ 2) := rfl

theorem value_terminal {K T R : ℝ} (hKT : K < T) (hTR : T < R) (F : C(Icc K T, ℝ)) :
    value (linearMap hKT hTR F) ⟨T, ⟨hKT.le, le_rfl⟩⟩ = 0 :=
  ScalarGaugeGreenCalculus.response_right R T (IccExtend hKT.le F)

theorem velocity_terminal {K T R : ℝ} (hKT : K < T) (hTR : T < R) (F : C(Icc K T, ℝ)) :
    velocity (linearMap hKT hTR F) ⟨T, ⟨hKT.le, le_rfl⟩⟩ = 0 :=
  ScalarGaugeGreenCalculus.responseJet_right R T (IccExtend hKT.le F)

/-- The intrinsic velocity has the exact gauge equation as its within derivative. -/
theorem hasDerivWithinAt_velocity {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    HasDerivWithinAt (IccExtend hKT.le (velocity (linearMap hKT hTR F)))
      (velocity (linearMap hKT hTR F) x / (R - x) +
        value (linearMap hKT hTR F) x / (R - x) ^ 2 + F x) (Icc K T) (x : ℝ) := by
  have hd := (ScalarGaugeGreenCalculus.hasDerivWithinAt_responseJet hTR
    F.continuous.Icc_extend'.continuousOn x.property).congr_of_mem
      (f₁ := IccExtend hKT.le (velocity (linearMap hKT hTR F)))
      (fun y hy => IccExtend_of_mem hKT.le (velocity (linearMap hKT hTR F)) hy) x.property
  apply hd.congr_deriv
  simp only [IccExtend_of_mem hKT.le F x.property, value_linearMap, velocity_linearMap,
    ScalarGaugeGreenCalculus.response, ScalarGaugeGreenCalculus.responseJet]

/-- Any intrinsic solution with the gauge equation and zero terminal data is this response. -/
theorem eq_linearMap_of_equation {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (F : C(Icc K T, ℝ)) (z : Jet K T)
    (hEq : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity z))
      (velocity z x / (R - x) + value z x / (R - x) ^ 2 + F x) (Icc K T) (x : ℝ))
    (hz : value z ⟨T, ⟨hKT.le, le_rfl⟩⟩ = 0)
    (hzp : velocity z ⟨T, ⟨hKT.le, le_rfl⟩⟩ = 0) : z = linearMap hKT hTR F := by
  have hu : ∀ x ∈ Icc K T, HasDerivWithinAt (IccExtend hKT.le (value z))
      (IccExtend hKT.le (velocity z) x) (Icc K T) x :=
    fun x hx => (hasDerivWithinAt_IccExtend_value hKT.le z ⟨x, hx⟩).congr_deriv
      (IccExtend_of_mem hKT.le (velocity z) hx).symm
  have hup : ∀ x ∈ Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity z))
      (IccExtend hKT.le (velocity z) x / (R - x) +
        IccExtend hKT.le (value z) x / (R - x) ^ 2 + IccExtend hKT.le F x) (Icc K T) x :=
    fun x hx => (hEq ⟨x, hx⟩).congr_deriv (by simp only [IccExtend_of_mem hKT.le _ hx])
  have heq := ScalarGaugeGreenCalculus.eq_response_of_solution hKT.le hTR
    F.continuous.Icc_extend'.continuousOn hu hup
    ((IccExtend_of_mem hKT.le (value z) ⟨hKT.le, le_rfl⟩).trans hz)
    ((IccExtend_of_mem hKT.le (velocity z) ⟨hKT.le, le_rfl⟩).trans hzp)
  apply IntervalC1.ext_value hKT
  exact fun x => (IccExtend_of_mem hKT.le (value z) x.property).symm.trans (heq x x.property).1

end GiantVortex.ContinuousIntervalGaugeResponse
end
