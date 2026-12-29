module

public import GiantVortex.ScalarHalfLineFrame
public import GiantVortex.ScalarMixedGreenCalculus
public import GiantVortex.MagneticHalfLineCalculus
import Mathlib.Tactic.LinearCombination

/-! The literal split noncompact Green integral and its endpoint differential identities. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.ScalarHalfLine

@[expose] noncomputable def response (d ell F : ℝ → ℝ) (K x : ℝ) : ℝ :=
  -d x * (∫ s in K..x, ell s * F s) - ell x * (∫ s in Ici x, d s * F s)

@[expose] noncomputable def responseJet (d dp ell ellp F : ℝ → ℝ) (K x : ℝ) : ℝ :=
  -dp x * (∫ s in K..x, ell s * F s) - ellp x * (∫ s in Ici x, d s * F s)

theorem response_left {d ell F : ℝ → ℝ} {K : ℝ} (h : ell K = 0) :
    response d ell F K K = 0 := by
  simp only [response, intervalIntegral.integral_same, mul_zero, h, zero_mul, sub_zero]

theorem tendsto_finite_response {d ell F : ℝ → ℝ} {K x : ℝ}
    (hi : IntegrableOn (fun s => d s * F s) (Ici x)) :
    Tendsto (fun T => ScalarMixedGreenCalculus.response d ell F K T x) atTop
      (𝓝 (response d ell F K x)) := by
  simpa only [response, ScalarMixedGreenCalculus.response, integral_Ici_eq_integral_Ioi, id_eq] using
    tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (intervalIntegral_tendsto_integral_Ioi x
        ((integrableOn_Ici_iff_integrableOn_Ioi).mp hi) tendsto_id))

theorem tendsto_finite_responseJet {d dp ell ellp F : ℝ → ℝ} {K x : ℝ}
    (hi : IntegrableOn (fun s => d s * F s) (Ici x)) :
    Tendsto (fun T => ScalarMixedGreenCalculus.responseJet d dp ell ellp F K T x) atTop
      (𝓝 (responseJet d dp ell ellp F K x)) := by
  simpa only [responseJet, ScalarMixedGreenCalculus.responseJet, integral_Ici_eq_integral_Ioi, id_eq] using
    tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (intervalIntegral_tendsto_integral_Ioi x
        ((integrableOn_Ici_iff_integrableOn_Ioi).mp hi) tendsto_id))

theorem hasDerivWithinAt_response {K x : ℝ} {d dp ell ellp F : ℝ → ℝ}
    (hd : ∀ y ∈ Ici K, HasDerivWithinAt d (dp y) (Ici K) y)
    (hell : ∀ y ∈ Ici K, HasDerivWithinAt ell (ellp y) (Ici K) y)
    (hF : ContinuousOn F (Ici K)) (hi : IntegrableOn (fun s => d s * F s) (Ici K))
    (hx : x ∈ Ici K) :
    HasDerivWithinAt (response d ell F K) (responseJet d dp ell ellp F K x) (Ici K) x := by
  apply (((hd x hx).neg.mul (primitive_hasDerivWithinAt
    ((show ContinuousOn ell (Ici K) from fun y hy => (hell y hy).continuousWithinAt).mul hF) hx)).sub
    ((hell x hx).mul (MagneticHalfLine.tail_hasDerivWithinAt
      ((show ContinuousOn d (Ici K) from fun y hy => (hd y hy).continuousWithinAt).mul hF) hi hx))).congr_deriv
  dsimp only [responseJet, Pi.mul_apply, Pi.neg_apply]
  ring

theorem hasDerivWithinAt_responseJet {K x : ℝ} {V d dp ell ellp F : ℝ → ℝ}
    (hd : ∀ y ∈ Ici K, HasDerivWithinAt d (dp y) (Ici K) y)
    (hdp : ∀ y ∈ Ici K, HasDerivWithinAt dp (V y * d y) (Ici K) y)
    (hell : ∀ y ∈ Ici K, HasDerivWithinAt ell (ellp y) (Ici K) y)
    (hellp : ∀ y ∈ Ici K, HasDerivWithinAt ellp (V y * ell y) (Ici K) y)
    (hW : ∀ y ∈ Ici K, ell y * dp y - ellp y * d y = -1)
    (hF : ContinuousOn F (Ici K)) (hi : IntegrableOn (fun s => d s * F s) (Ici K))
    (hx : x ∈ Ici K) :
    HasDerivWithinAt (responseJet d dp ell ellp F K)
      (V x * response d ell F K x + F x) (Ici K) x := by
  apply (((hdp x hx).neg.mul (primitive_hasDerivWithinAt
    ((show ContinuousOn ell (Ici K) from fun y hy => (hell y hy).continuousWithinAt).mul hF) hx)).sub
    ((hellp x hx).mul (MagneticHalfLine.tail_hasDerivWithinAt
      ((show ContinuousOn d (Ici K) from fun y hy => (hd y hy).continuousWithinAt).mul hF) hi hx))).congr_deriv
  dsimp only [response, Pi.mul_apply, Pi.neg_apply]
  linear_combination -(F x) * hW x hx

end GiantVortex.ScalarHalfLine
end
