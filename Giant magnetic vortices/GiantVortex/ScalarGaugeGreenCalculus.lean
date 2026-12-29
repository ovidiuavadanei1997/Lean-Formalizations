module

public import GiantVortex.ScalarMixedGreenCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Generic finite-interval Green calculus for the scalar gauge equation. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarGaugeGreenCalculus

/-- Literal terminal Green response on the nonsingular side of `R`. -/
@[expose] noncomputable def response (R T : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in x..T, ((s - x) - (s - x) ^ 2 / (2 * (R - x))) * F s

/-- First jet expressed through the two terminal moments. -/
@[expose] noncomputable def responseJet (R T : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(∫ s in x..T, F s) / 2 - (∫ s in x..T, (R - s) ^ 2 * F s) / (2 * (R - x) ^ 2)

theorem kernel_eq (R x s : ℝ) (hne : R - x ≠ 0) :
    (s - x) - (s - x) ^ 2 / (2 * (R - x)) =
      (R - x) / 2 - (R - s) ^ 2 / (2 * (R - x)) := by
  field_simp
  ring

theorem response_eq_moments {R T x : ℝ} {F : ℝ → ℝ} (hne : R - x ≠ 0)
    (hxT : x ≤ T) (hF : ContinuousOn F (Icc x T)) :
    response R T F x = (R - x) / 2 * (∫ s in x..T, F s) -
      (∫ s in x..T, (R - s) ^ 2 * F s) / (2 * (R - x)) := by
  have hi : IntervalIntegrable F volume x T := hF.intervalIntegrable_of_Icc hxT
  have hj : IntervalIntegrable (fun s => (R - s) ^ 2 * F s) volume x T :=
    (((continuous_const.sub continuous_id).pow 2).continuousOn.mul hF).intervalIntegrable_of_Icc hxT
  simp_rw [response, kernel_eq R x _ hne, sub_mul, div_mul_eq_mul_div]
  rw [intervalIntegral.integral_sub ((hi.const_mul (R - x)).div_const 2)
    (hj.div_const (2 * (R - x))), intervalIntegral.integral_div,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul]

theorem hasDerivWithinAt_response {K T R x : ℝ} {F : ℝ → ℝ}
    (hTR : T < R) (hF : ContinuousOn F (Icc K T)) (hx : x ∈ Icc K T) :
    HasDerivWithinAt (response R T F) (responseJet R T F x) (Icc K T) x := by
  have hne : ∀ y ∈ Icc K T, R - y ≠ 0 :=
    fun _ hy => ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hy.2 hTR))
  have hi := FiniteWeberVolterra.primitive_hasDerivWithinAt_left hF hx
  have hj := FiniteWeberVolterra.primitive_hasDerivWithinAt_left (f := fun s => (R - s) ^ 2 * F s)
    (((continuous_const.sub continuous_id).pow 2).continuousOn.mul hF) hx
  have hc : HasDerivWithinAt (fun y : ℝ => R - y) (-1) (Icc K T) x :=
    (hasDerivWithinAt_id x (Icc K T)).const_sub R
  refine (show HasDerivWithinAt (fun y => (R - y) / 2 * (∫ s in y..T, F s) -
      (∫ s in y..T, (R - s) ^ 2 * F s) / (2 * (R - y)))
      (responseJet R T F x) (Icc K T) x from ?_).congr_of_mem
    (fun y hy => response_eq_moments (hne y hy) hy.2
      (hF.mono (Icc_subset_Icc hy.1 le_rfl))) hx
  apply (((hc.div_const 2).mul hi).sub
    (hj.div (hc.const_mul 2) (mul_ne_zero (by norm_num) (hne x hx)))).congr_deriv
  simp only [responseJet]
  field_simp [hne x hx]
  ring

theorem hasDerivWithinAt_responseJet {K T R x : ℝ} {F : ℝ → ℝ}
    (hTR : T < R) (hF : ContinuousOn F (Icc K T)) (hx : x ∈ Icc K T) :
    HasDerivWithinAt (responseJet R T F)
      (responseJet R T F x / (R - x) + response R T F x / (R - x) ^ 2 + F x)
      (Icc K T) x := by
  have hne : R - x ≠ 0 := ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hx.2 hTR))
  have hi := FiniteWeberVolterra.primitive_hasDerivWithinAt_left hF hx
  have hj := FiniteWeberVolterra.primitive_hasDerivWithinAt_left (f := fun s => (R - s) ^ 2 * F s)
    (((continuous_const.sub continuous_id).pow 2).continuousOn.mul hF) hx
  have hc : HasDerivWithinAt (fun y : ℝ => R - y) (-1) (Icc K T) x :=
    (hasDerivWithinAt_id x (Icc K T)).const_sub R
  apply ((hi.neg.div_const 2).sub
    (hj.div ((hc.pow 2).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hne)))).congr_deriv
  rw [response_eq_moments hne hx.2 (hF.mono (Icc_subset_Icc hx.1 le_rfl))]
  simp only [responseJet, Pi.pow_apply, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  field_simp [hne]
  ring

theorem response_right (R T : ℝ) (F : ℝ → ℝ) : response R T F T = 0 := by
  simp only [response, intervalIntegral.integral_same]

theorem responseJet_right (R T : ℝ) (F : ℝ → ℝ) : responseJet R T F T = 0 := by
  simp only [responseJet, intervalIntegral.integral_same, neg_zero, zero_div, sub_zero]

theorem continuousOn_response {K T R : ℝ} {F : ℝ → ℝ}
    (hTR : T < R) (hF : ContinuousOn F (Icc K T)) :
    ContinuousOn (response R T F) (Icc K T) :=
  fun _ hx => (hasDerivWithinAt_response hTR hF hx).continuousWithinAt

theorem continuousOn_responseJet {K T R : ℝ} {F : ℝ → ℝ}
    (hTR : T < R) (hF : ContinuousOn F (Icc K T)) :
    ContinuousOn (responseJet R T F) (Icc K T) :=
  fun _ hx => (hasDerivWithinAt_responseJet hTR hF hx).continuousWithinAt

/-- Zero terminal Cauchy data force the homogeneous gauge solution to vanish. -/
theorem homogeneous_terminal_zero {K T R : ℝ} (hKT : K ≤ T) (hTR : T < R)
    {u up : ℝ → ℝ}
    (hu : ∀ x ∈ Icc K T, HasDerivWithinAt u (up x) (Icc K T) x)
    (hup : ∀ x ∈ Icc K T,
      HasDerivWithinAt up (up x / (R - x) + u x / (R - x) ^ 2) (Icc K T) x)
    (huT : u T = 0) (hupT : up T = 0) :
    ∀ x ∈ Icc K T, u x = 0 ∧ up x = 0 := by
  have hne : ∀ y ∈ Icc K T, R - y ≠ 0 :=
    fun _ hy => ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hy.2 hTR))
  have hz : ∀ x ∈ Icc K T, HasDerivWithinAt (fun y : ℝ => R - y) (-1) (Icc K T) x :=
    fun x _ => (hasDerivWithinAt_id x (Icc K T)).const_sub R
  have hinv : ∀ x ∈ Icc K T,
      HasDerivWithinAt (fun y => (R - y) * (u y + (R - y) * up y)) 0 (Icc K T) x := by
    intro x hx
    apply ((hz x hx).mul ((hu x hx).add ((hz x hx).mul (hup x hx)))).congr_deriv
    simp only [Pi.add_apply, Pi.mul_apply]
    field_simp [hne x hx]
    ring
  have hinv0 : ∀ x ∈ Icc K T, (R - x) * (u x + (R - x) * up x) = 0 := by
    intro x hx
    simpa only [huT, hupT, mul_zero, add_zero] using
      (ScalarMixedGreenCalculus.eq_of_hasDerivWithinAt_zero hinv hx ⟨hKT, le_rfl⟩)
  have hsum : ∀ x ∈ Icc K T, u x + (R - x) * up x = 0 :=
    fun x hx => (mul_eq_zero.mp (hinv0 x hx)).resolve_left (hne x hx)
  have hnum : ∀ x ∈ Icc K T, up x * (R - x) - u x * (-1) = 0 := by
    intro x hx
    simpa only [mul_neg_one, sub_neg_eq_add, mul_comm, add_comm] using hsum x hx
  have hquot : ∀ x ∈ Icc K T,
      HasDerivWithinAt (fun y => u y / (R - y)) 0 (Icc K T) x :=
    fun x hx => ((hu x hx).div (hz x hx) (hne x hx)).congr_deriv
      (by rw [hnum x hx, zero_div])
  intro x hx
  have hq0 : u x / (R - x) = 0 := by
    simpa only [huT, zero_div] using
      (ScalarMixedGreenCalculus.eq_of_hasDerivWithinAt_zero hquot hx ⟨hKT, le_rfl⟩)
  have hux : u x = 0 := (div_eq_zero_iff.mp hq0).resolve_right (hne x hx)
  have hp0 : (R - x) * up x = 0 := by
    simpa only [hux, zero_add] using hsum x hx
  exact ⟨hux, (mul_eq_zero.mp hp0).resolve_left (hne x hx)⟩

/-- The literal response is the unique solution with zero terminal Cauchy data. -/
theorem eq_response_of_solution {K T R : ℝ} (hKT : K ≤ T) (hTR : T < R)
    {F u up : ℝ → ℝ} (hF : ContinuousOn F (Icc K T))
    (hu : ∀ x ∈ Icc K T, HasDerivWithinAt u (up x) (Icc K T) x)
    (hup : ∀ x ∈ Icc K T,
      HasDerivWithinAt up (up x / (R - x) + u x / (R - x) ^ 2 + F x) (Icc K T) x)
    (huT : u T = 0) (hupT : up T = 0) :
    ∀ x ∈ Icc K T, u x = response R T F x ∧ up x = responseJet R T F x := by
  have hd : ∀ x ∈ Icc K T, HasDerivWithinAt (fun y => u y - response R T F y)
      (up x - responseJet R T F x) (Icc K T) x :=
    fun x hx => (hu x hx).sub (hasDerivWithinAt_response hTR hF hx)
  have hdp : ∀ x ∈ Icc K T, HasDerivWithinAt (fun y => up y - responseJet R T F y)
      ((up x - responseJet R T F x) / (R - x) +
        (u x - response R T F x) / (R - x) ^ 2) (Icc K T) x :=
    fun x hx => ((hup x hx).sub (hasDerivWithinAt_responseJet hTR hF hx)).congr_deriv (by ring)
  exact fun x hx => (homogeneous_terminal_zero hKT hTR hd hdp
    (by simp only [huT, response_right, sub_self])
    (by simp only [hupT, responseJet_right, sub_self]) x hx).imp sub_eq_zero.mp sub_eq_zero.mp

end GiantVortex.ScalarGaugeGreenCalculus
end
