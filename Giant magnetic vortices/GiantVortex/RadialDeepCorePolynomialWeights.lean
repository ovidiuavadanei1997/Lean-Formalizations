module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial weights used when combining inner and intermediate scalar estimates. -/

public section
namespace GiantVortex.RadialCore

theorem scalar_polynomial_weights_le {n R K B : ℝ}
    (hR : 1 ≤ R) (hn : 0 ≤ n) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hscale : n ≤ K * R ^ 2) :
    n * Real.sqrt R ≤ K * R ^ 5 ∧
      (1 + n ^ 2 + B) * Real.sqrt R ≤ (1 + K ^ 2 + B) * R ^ 5 := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hsqrt : Real.sqrt R ≤ R := Real.sqrt_le_self_iff.mpr (Or.inr hR)
  have hsqrt3 : Real.sqrt R ≤ R ^ 3 := by nlinarith only [hsqrt, mul_le_mul_of_nonneg_left hR2 hR0]
  have hfirst := mul_le_mul hscale hsqrt3 (Real.sqrt_nonneg R) (mul_nonneg hK (sq_nonneg R))
  have hnsquare := pow_le_pow_left₀ hn hscale 2
  have hsmall := mul_le_mul_of_nonneg_left hR4 (add_nonneg zero_le_one hB)
  have hcoeff : 1 + n ^ 2 + B ≤ (1 + K ^ 2 + B) * R ^ 4 := by nlinarith only [hnsquare, hsmall]
  have hcoeff0 : 0 ≤ (1 + K ^ 2 + B) * R ^ 4 := mul_nonneg (add_nonneg (add_nonneg zero_le_one (sq_nonneg K)) hB) (pow_nonneg hR0 4)
  have hsecond := mul_le_mul hcoeff hsqrt (Real.sqrt_nonneg R) hcoeff0
  constructor
  convert hfirst using 1
  ring
  convert hsecond using 1
  ring

end GiantVortex.RadialCore
end
