module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact polynomial scaling between the original and comparison Gaussian weights. -/

public section
namespace GiantVortex

theorem gaussian_weight_le_scaled {K x c p q : ℝ} (hK : -1 < K) (hx : K ≤ x)
    (hpq : p ≤ q) :
    (1+x)^p*Real.exp (-c*(x^2-K^2)) ≤
      (1+K)^(p-q)*((1+x)^q*Real.exp (-c*(x^2-K^2))) := by
  have hbase : 0 < 1+K := by linarith only [hK]
  have hxbase : 0 < 1+x := by linarith only [hbase, hx]
  have hpow := Real.rpow_le_rpow_of_nonpos hbase (show 1+K ≤ 1+x by linarith only [hx]) (sub_nonpos.mpr hpq)
  calc
    _ = (1+x)^(p-q)*((1+x)^q*Real.exp (-c*(x^2-K^2))) := by
      rw [← mul_assoc, ← Real.rpow_add hxbase, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (mul_nonneg (Real.rpow_nonneg hxbase.le _) (Real.exp_pos _).le)

theorem gaussian_radius_scaling {K p q ε : ℝ} (hK : -1 < K) :
    (1+K)^(p-q)*(ε*(1+K)^(-p)) = ε*(1+K)^(-q) := by
  rw [mul_left_comm, ← Real.rpow_add (show 0 < 1+K by linarith only [hK]),
    show p-q+-p = -q by ring]

end GiantVortex
end
