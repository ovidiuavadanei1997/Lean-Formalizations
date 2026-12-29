module

public import GiantVortex.ScalarHalfLineGreenCalculus
import Mathlib.Tactic.Ring

/-! Linearity of the literal split scalar Green integral. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarHalfLine

theorem response_add {d ell F G : ℝ → ℝ} {K x : ℝ}
    (hF0 : IntervalIntegrable (fun s => ell s*F s) volume K x)
    (hG0 : IntervalIntegrable (fun s => ell s*G s) volume K x)
    (hF1 : IntegrableOn (fun s => d s*F s) (Ici x))
    (hG1 : IntegrableOn (fun s => d s*G s) (Ici x)) :
    response d ell (fun s => F s+G s) K x =
      response d ell F K x+response d ell G K x := by
  simp only [response, mul_add, intervalIntegral.integral_add hF0 hG0, integral_add hF1 hG1]
  ring

theorem response_const_mul (d ell F : ℝ → ℝ) (K x t : ℝ) :
    response d ell (fun s => t*F s) K x = t*response d ell F K x := by
  simp only [response, mul_left_comm _ t, intervalIntegral.integral_const_mul, integral_const_mul]
  ring

end GiantVortex.ScalarHalfLine
end
