module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Radius-polynomial control of the far-core square-integral coefficient. -/

public section
namespace GiantVortex.RadialOrigin

theorem core_scalar_integral_coefficient_le {N R K : ℝ}
    (hR : 1 ≤ R) (hK : 0 ≤ K) (hN : 0 ≤ N) (hNR : N ≤ K * R ^ 2) :
    R * (1 + R ^ 2) ^ 2 + 161 * N ^ 4 + R * (N ^ 2 + R + 5) ^ 2 ≤
      (4 + 161 * K ^ 4 + (K ^ 2 + 6) ^ 2) * R ^ 9 := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hpow : ∀ a b : ℕ, a ≤ b → R ^ a ≤ R ^ b := fun _ _ hab => pow_le_pow_right₀ hR hab
  have hN2 : N ^ 2 ≤ K ^ 2 * R ^ 4 := by
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ hN hNR 2
  have hN4 : N ^ 4 ≤ K ^ 4 * R ^ 8 := by
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ hN hNR 4
  have hweight : 1 + R ^ 2 ≤ 2 * R ^ 4 := by
    linarith only [hpow 0 4 (by decide), hpow 2 4 (by decide)]
  have hjet : N ^ 2 + R + 5 ≤ (K ^ 2 + 6) * R ^ 4 := by
    nlinarith only [hN2, hpow 0 4 (by decide), hpow 1 4 (by decide)]
  have hw : R * (1 + R ^ 2) ^ 2 ≤ 4 * R ^ 9 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg zero_le_one (sq_nonneg R)) hweight 2) hR0).trans_eq (by ring)
  have hn : 161 * N ^ 4 ≤ (161 * K ^ 4) * R ^ 9 :=
    (mul_le_mul_of_nonneg_left
      (hN4.trans (mul_le_mul_of_nonneg_left (hpow 8 9 (by decide)) (pow_nonneg hK 4)))
      (by norm_num : (0 : ℝ) ≤ 161)).trans_eq (by ring)
  have hj : R * (N ^ 2 + R + 5) ^ 2 ≤ (K ^ 2 + 6) ^ 2 * R ^ 9 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith only [sq_nonneg N, hR0] : 0 ≤ N ^ 2 + R + 5) hjet 2) hR0).trans_eq (by ring)
  exact (add_le_add (add_le_add hw hn) hj).trans_eq (by ring)

end GiantVortex.RadialOrigin
end
