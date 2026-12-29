module

public import GiantVortex.ScalarReductionOfOrder
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Closed-interval calculus for the split scalar mixed Green response.
All inputs are generic scalar functions and explicit differential identities. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarMixedGreenCalculus

/-- The split integral response for a unit-Wronskian pair. -/
@[expose] noncomputable def response (d ell F : ℝ → ℝ) (K T x : ℝ) : ℝ :=
  -d x * (∫ s in K..x, ell s * F s) - ell x * (∫ s in x..T, d s * F s)

/-- The derivative formula, after cancellation at the moving split point. -/
@[expose] noncomputable def responseJet (d dp ell ellp F : ℝ → ℝ) (K T x : ℝ) : ℝ :=
  -dp x * (∫ s in K..x, ell s * F s) - ellp x * (∫ s in x..T, d s * F s)

theorem hasDerivWithinAt_response {K T x : ℝ} {d dp ell ellp F : ℝ → ℝ}
    (hd : ∀ y ∈ Icc K T, HasDerivWithinAt d (dp y) (Icc K T) y)
    (hell : ∀ y ∈ Icc K T, HasDerivWithinAt ell (ellp y) (Icc K T) y)
    (hF : ContinuousOn F (Icc K T)) (hx : x ∈ Icc K T) :
    HasDerivWithinAt (response d ell F K T) (responseJet d dp ell ellp F K T x)
      (Icc K T) x := by
  have hleft := FiniteWeberVolterra.primitive_hasDerivWithinAt_right
    ((show ContinuousOn ell (Icc K T) from fun y hy => (hell y hy).continuousWithinAt).mul hF) hx
  have hright := FiniteWeberVolterra.primitive_hasDerivWithinAt_left
    ((show ContinuousOn d (Icc K T) from fun y hy => (hd y hy).continuousWithinAt).mul hF) hx
  apply (((hd x hx).neg.mul hleft).sub ((hell x hx).mul hright)).congr_deriv
  simp only [responseJet, Pi.mul_apply, Pi.neg_apply]
  ring

theorem hasDerivWithinAt_responseJet {K T x : ℝ} {V d dp ell ellp F : ℝ → ℝ}
    (hd : ∀ y ∈ Icc K T, HasDerivWithinAt d (dp y) (Icc K T) y)
    (hdp : ∀ y ∈ Icc K T, HasDerivWithinAt dp (V y * d y) (Icc K T) y)
    (hell : ∀ y ∈ Icc K T, HasDerivWithinAt ell (ellp y) (Icc K T) y)
    (hellp : ∀ y ∈ Icc K T, HasDerivWithinAt ellp (V y * ell y) (Icc K T) y)
    (hW : ∀ y ∈ Icc K T, ell y * dp y - ellp y * d y = -1)
    (hF : ContinuousOn F (Icc K T)) (hx : x ∈ Icc K T) :
    HasDerivWithinAt (responseJet d dp ell ellp F K T)
      (V x * response d ell F K T x + F x) (Icc K T) x := by
  have hleft := FiniteWeberVolterra.primitive_hasDerivWithinAt_right
    ((show ContinuousOn ell (Icc K T) from fun y hy => (hell y hy).continuousWithinAt).mul hF) hx
  have hright := FiniteWeberVolterra.primitive_hasDerivWithinAt_left
    ((show ContinuousOn d (Icc K T) from fun y hy => (hd y hy).continuousWithinAt).mul hF) hx
  apply (((hdp x hx).neg.mul hleft).sub ((hellp x hx).mul hright)).congr_deriv
  simp only [response, Pi.mul_apply, Pi.neg_apply]
  linear_combination -(F x) * hW x hx

theorem response_left {d ell F : ℝ → ℝ} {K T : ℝ} (hellK : ell K = 0) :
    response d ell F K T K = 0 := by
  simp only [response, intervalIntegral.integral_same, mul_zero, hellK, zero_mul, sub_zero]

theorem response_wronskian_right (d dp ell ellp F : ℝ → ℝ) (K T : ℝ) :
    response d ell F K T T * dp T - responseJet d dp ell ellp F K T T * d T = 0 := by
  simp only [response, responseJet, intervalIntegral.integral_same, mul_zero, sub_zero]
  ring

theorem eq_of_hasDerivWithinAt_zero {K T : ℝ} {f : ℝ → ℝ}
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt f 0 (Icc K T) x)
    {x y : ℝ} (hx : x ∈ Icc K T) (hy : y ∈ Icc K T) : f x = f y := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ : ℝ => (0 : ℝ)) (C := 0) hd
    (fun _ _ => by simp only [norm_zero, le_rfl]) (convex_Icc K T) hx hy
  have hz : f y - f x = 0 := norm_le_zero_iff.mp (by simpa only [zero_mul] using h)
  exact (sub_eq_zero.mp hz).symm

theorem homogeneous_mixed_zero {K T : ℝ} (hKT : K ≤ T) {V d dp u up : ℝ → ℝ}
    (hd : ∀ y ∈ Icc K T, HasDerivWithinAt d (dp y) (Icc K T) y)
    (hdp : ∀ y ∈ Icc K T, HasDerivWithinAt dp (V y * d y) (Icc K T) y)
    (hu : ∀ y ∈ Icc K T, HasDerivWithinAt u (up y) (Icc K T) y)
    (hup : ∀ y ∈ Icc K T, HasDerivWithinAt up (V y * u y) (Icc K T) y)
    (hne : ∀ y ∈ Icc K T, d y ≠ 0) (huK : u K = 0)
    (hWT : u T * dp T - up T * d T = 0) :
    ∀ x ∈ Icc K T, u x = 0 ∧ up x = 0 := by
  have hWd : ∀ x ∈ Icc K T,
      HasDerivWithinAt (fun t => u t * dp t - up t * d t) 0 (Icc K T) x :=
    fun x hx => (((hu x hx).mul (hdp x hx)).sub ((hup x hx).mul (hd x hx))).congr_deriv
      (by ring)
  have hWzero : ∀ x ∈ Icc K T, u x * dp x - up x * d x = 0 :=
    fun x hx => (eq_of_hasDerivWithinAt_zero hWd hx ⟨hKT, le_rfl⟩).trans hWT
  have hnum : ∀ x ∈ Icc K T, up x * d x - u x * dp x = 0 :=
    fun x hx => sub_eq_zero.mpr (sub_eq_zero.mp (hWzero x hx)).symm
  have hqd : ∀ x ∈ Icc K T, HasDerivWithinAt (fun t => u t / d t) 0 (Icc K T) x :=
    fun x hx => ((hu x hx).div (hd x hx) (hne x hx)).congr_deriv
      (by rw [hnum x hx, zero_div])
  intro x hx
  have hqx : u x / d x = 0 := by
    simpa only [huK, zero_div] using
      (eq_of_hasDerivWithinAt_zero hqd hx ⟨le_rfl, hKT⟩)
  have hux : u x = 0 := (div_eq_zero_iff.mp hqx).resolve_right (hne x hx)
  have hprod : up x * d x = 0 := by
    simpa only [hux, zero_mul, sub_zero] using hnum x hx
  exact ⟨hux, (mul_eq_zero.mp hprod).resolve_right (hne x hx)⟩

/-- Mixed boundary data determine a forced scalar solution and its first jet. -/
theorem mixed_solution_unique {K T : ℝ} (hKT : K ≤ T) {V d dp F u up v vp : ℝ → ℝ}
    (hd : ∀ y ∈ Icc K T, HasDerivWithinAt d (dp y) (Icc K T) y)
    (hdp : ∀ y ∈ Icc K T, HasDerivWithinAt dp (V y * d y) (Icc K T) y)
    (hu : ∀ y ∈ Icc K T, HasDerivWithinAt u (up y) (Icc K T) y)
    (hup : ∀ y ∈ Icc K T, HasDerivWithinAt up (V y * u y + F y) (Icc K T) y)
    (hv : ∀ y ∈ Icc K T, HasDerivWithinAt v (vp y) (Icc K T) y)
    (hvp : ∀ y ∈ Icc K T, HasDerivWithinAt vp (V y * v y + F y) (Icc K T) y)
    (hne : ∀ y ∈ Icc K T, d y ≠ 0) (hK : u K = v K)
    (hT : u T * dp T - up T * d T = v T * dp T - vp T * d T) :
    ∀ x ∈ Icc K T, u x = v x ∧ up x = vp x := by
  have hdiff : ∀ y ∈ Icc K T,
      HasDerivWithinAt (fun t => u t - v t) (up y - vp y) (Icc K T) y :=
    fun y hy => (hu y hy).sub (hv y hy)
  have hdiffp : ∀ y ∈ Icc K T,
      HasDerivWithinAt (fun t => up t - vp t) (V y * (u y - v y)) (Icc K T) y :=
    fun y hy => ((hup y hy).sub (hvp y hy)).congr_deriv (by ring)
  have hdiffT : (u T - v T) * dp T - (up T - vp T) * d T = 0 := by
    linear_combination hT
  exact fun x hx => (homogeneous_mixed_zero hKT hd hdp hdiff hdiffp hne
    (sub_eq_zero.mpr hK) hdiffT x hx).imp sub_eq_zero.mp sub_eq_zero.mp

theorem continuousOn_response {K T : ℝ} {d dp ell ellp F : ℝ → ℝ}
    (hd : ∀ y ∈ Icc K T, HasDerivWithinAt d (dp y) (Icc K T) y)
    (hell : ∀ y ∈ Icc K T, HasDerivWithinAt ell (ellp y) (Icc K T) y)
    (hF : ContinuousOn F (Icc K T)) : ContinuousOn (response d ell F K T) (Icc K T) :=
  fun _ hx => (hasDerivWithinAt_response hd hell hF hx).continuousWithinAt

theorem continuousOn_responseJet {K T : ℝ} {V d dp ell ellp F : ℝ → ℝ}
    (hd : ∀ y ∈ Icc K T, HasDerivWithinAt d (dp y) (Icc K T) y)
    (hdp : ∀ y ∈ Icc K T, HasDerivWithinAt dp (V y * d y) (Icc K T) y)
    (hell : ∀ y ∈ Icc K T, HasDerivWithinAt ell (ellp y) (Icc K T) y)
    (hellp : ∀ y ∈ Icc K T, HasDerivWithinAt ellp (V y * ell y) (Icc K T) y)
    (hW : ∀ y ∈ Icc K T, ell y * dp y - ellp y * d y = -1)
    (hF : ContinuousOn F (Icc K T)) :
    ContinuousOn (responseJet d dp ell ellp F K T) (Icc K T) :=
  fun _ hx => (hasDerivWithinAt_responseJet hd hdp hell hellp hW hF hx).continuousWithinAt

theorem response_add {d ell F G : ℝ → ℝ} {K T x : ℝ}
    (hLF : IntervalIntegrable (fun s => ell s * F s) volume K x)
    (hLG : IntervalIntegrable (fun s => ell s * G s) volume K x)
    (hDF : IntervalIntegrable (fun s => d s * F s) volume x T)
    (hDG : IntervalIntegrable (fun s => d s * G s) volume x T) :
    response d ell (fun s => F s + G s) K T x =
      response d ell F K T x + response d ell G K T x := by
  simp only [response, mul_add, intervalIntegral.integral_add hLF hLG,
    intervalIntegral.integral_add hDF hDG]
  ring

theorem response_const_mul (d ell F : ℝ → ℝ) (K T x c : ℝ) :
    response d ell (fun s => c * F s) K T x = c * response d ell F K T x := by
  simp only [response, mul_left_comm _ c, intervalIntegral.integral_const_mul]
  ring

theorem responseJet_add {d dp ell ellp F G : ℝ → ℝ} {K T x : ℝ}
    (hLF : IntervalIntegrable (fun s => ell s * F s) volume K x)
    (hLG : IntervalIntegrable (fun s => ell s * G s) volume K x)
    (hDF : IntervalIntegrable (fun s => d s * F s) volume x T)
    (hDG : IntervalIntegrable (fun s => d s * G s) volume x T) :
    responseJet d dp ell ellp (fun s => F s + G s) K T x =
      responseJet d dp ell ellp F K T x + responseJet d dp ell ellp G K T x := by
  simp only [responseJet, mul_add, intervalIntegral.integral_add hLF hLG,
    intervalIntegral.integral_add hDF hDG]
  ring

theorem responseJet_const_mul (d dp ell ellp F : ℝ → ℝ) (K T x c : ℝ) :
    responseJet d dp ell ellp (fun s => c * F s) K T x =
      c * responseJet d dp ell ellp F K T x := by
  simp only [responseJet, mul_left_comm _ c, intervalIntegral.integral_const_mul]
  ring

end GiantVortex.ScalarMixedGreenCalculus
end
