module

public import GiantVortex.ScalarHalfLineGreenCalculus

/-! Literal half-line Green responses are independent of ambient frame
representatives below the left endpoint. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarHalfLine
open ScalarReductionOfOrder

theorem companion_eq_of_eqOn {K x : ℝ} {d e : ℝ → ℝ}
    (h : EqOn d e (Ici K)) (hx : K ≤ x) : companion d K x = companion e K x := by
  have hi : (∫ s in K..x,(d s^2)⁻¹) = ∫ s in K..x,(e s^2)⁻¹ :=
    intervalIntegral.integral_congr (fun s hs => by
      rw [uIcc_of_le hx] at hs
      rw [h hs.1])
  simp only [companion,h hx,hi]

theorem response_eq_of_frame_eqOn {K x : ℝ} {d e F : ℝ → ℝ}
    (h : EqOn d e (Ici K)) (hx : K ≤ x) :
    response d (companion d K) F K x = response e (companion e K) F K x := by
  have hl : (∫ s in K..x,companion d K s*F s) = ∫ s in K..x,companion e K s*F s :=
    intervalIntegral.integral_congr (fun s hs => by
      rw [uIcc_of_le hx] at hs
      rw [companion_eq_of_eqOn h hs.1])
  have hr : (∫ s in Ici x,d s*F s) = ∫ s in Ici x,e s*F s :=
    setIntegral_congr_fun measurableSet_Ici (fun s hs => by rw [h (hx.trans hs)])
  simp only [response,h hx,companion_eq_of_eqOn h hx,hl,hr]

end GiantVortex.ScalarHalfLine
end
