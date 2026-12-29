module

public import GiantVortex.LogarithmicWindowExponent
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-! A logarithmic-window cutoff chosen before K turns the nonlinear
Gaussian tail into an inverse-square radius error. -/

public section
namespace GiantVortex.NonlinearLeft

theorem logarithmic_tail_le_inv_sq {c Clog R : ℝ} (hc : 0 < c)
    (hClog : 1+1/(c/8) ≤ Clog) (hR : 1 ≤ R) :
    Real.exp (-(c/4)*(Clog*Real.sqrt (Real.log R))^2) ≤ 1/R^2 := by
  have hl := logarithmic_window_exponent_lower (by positivity : 0 < c/8) hClog hR
  have he : Real.exp (-(2*Real.log R)) = 1/R^2 := by
    rw [Real.exp_neg]
    change (Real.exp ((2:ℕ)*Real.log R))⁻¹ = 1/R^2
    rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le hR),one_div]
  exact (Real.exp_le_exp.mpr (by nlinarith only [hl])).trans_eq he

theorem residual_comparison_le_inv_radius {R D H e : ℝ}
    (hR : 1 ≤ R) (hH : 0 ≤ H) (he : e ≤ 1/R^2) :
    (3/2:ℝ)*(D/R+H*e) ≤ ((3/2:ℝ)*(D+H))/R := by
  have hRi : 0 < R := zero_lt_one.trans_le hR
  have hs : 1/R^2 ≤ 1/R := one_div_le_one_div_of_le hRi (by nlinarith only [hR])
  have hb := mul_le_mul_of_nonneg_left (he.trans hs) hH
  have hh := mul_le_mul_of_nonneg_left (add_le_add_left hb (D/R)) (by norm_num : (0:ℝ) ≤ 3/2)
  convert hh using 1 <;> ring

end GiantVortex.NonlinearLeft
end
