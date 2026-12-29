module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic bounds for the translated magnetic Cauchy data from scaled remainders. -/

public section
namespace GiantVortex.RadialCore

theorem magnetic_ratio_le {N R u K : ℝ} (hR : 0 < R) (hu : 0 < u)
    (hhalf : R / 2 ≤ u) (hK : 0 ≤ K) (hscale : N / R ^ 2 ≤ K) :
    N / (R * u) ≤ 2 * K := by
  have hN := (div_le_iff₀ (pow_pos hR 2)).mp hscale
  have hp := mul_nonneg (mul_nonneg hK hR.le) (show 0 ≤ 2 * u - R by linarith only [hhalf])
  apply (div_le_iff₀ (mul_pos hR hu)).mpr
  nlinarith only [hN, hp]

/-- Value and actual radial-expression derivative bounds; the next consumer
identifies these expressions with the translated Cauchy data. -/
theorem magnetic_cauchy_le {N R u a d K B B' : ℝ}
    (hR : 0 < R) (hu1 : 1 ≤ u) (hhalf : R / 2 ≤ u)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hB : 0 ≤ B) (hB' : 0 ≤ B') (ha : 0 ≤ a)
    (hscale : N / R ^ 2 ≤ K) (hRa : R * a ≤ B)
    (hd0 : 0 ≤ d + 2 * u / R ^ 2) (hRd : R * (d + 2 * u / R ^ 2) ≤ B') :
    |N / u * a| ≤ 2 * K * B ∧
      |N / u * d - N / u ^ 2 * a| ≤ 2 * K + 2 * K * B' + 2 * K * B := by
  have hu : 0 < u := zero_lt_one.trans_le hu1
  have hr := magnetic_ratio_le hR hu hhalf hK hscale
  have hr0 : 0 ≤ N / (R * u) := div_nonneg hN (mul_pos hR hu).le
  have hvEq : N / u * a = N / (R * u) * (R * a) := by
    field_simp
  have hv0 : 0 ≤ N / u * a := mul_nonneg (div_nonneg hN hu.le) ha
  have hv : N / u * a ≤ 2 * K * B := by
    rw [hvEq]
    exact mul_le_mul hr hRa (mul_nonneg hR.le ha) (by positivity)
  have ht0 : 0 ≤ N / (R * u) * (R * (d + 2 * u / R ^ 2)) :=
    mul_nonneg hr0 (mul_nonneg hR.le hd0)
  have ht : N / (R * u) * (R * (d + 2 * u / R ^ 2)) ≤ 2 * K * B' :=
    mul_le_mul hr hRd (mul_nonneg hR.le hd0) (by positivity)
  have hz0 : 0 ≤ (N / u * a) / u := div_nonneg hv0 hu.le
  have hz : (N / u * a) / u ≤ 2 * K * B := (div_le_self hv0 hu1).trans hv
  have hx0 : 0 ≤ N / R ^ 2 := div_nonneg hN (sq_nonneg R)
  have hdEq : N / u * d - N / u ^ 2 * a = -2 * (N / R ^ 2) +
      N / (R * u) * (R * (d + 2 * u / R ^ 2)) - (N / u * a) / u := by
    field_simp; ring
  have hKB : 0 ≤ 2 * K * B := by positivity
  have hKB' : 0 ≤ 2 * K * B' := by positivity
  refine ⟨by simpa only [abs_of_nonneg hv0] using hv, ?_⟩
  rw [hdEq, abs_le]
  constructor <;> linarith only [hscale, ht0, ht, hz0, hz, hx0, hK, hKB, hKB']

end GiantVortex.RadialCore
end
