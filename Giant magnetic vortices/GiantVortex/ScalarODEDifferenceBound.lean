module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative continuity of the scalar radial equation as its curvature term vanishes. -/

public section
namespace GiantVortex.RadialCompactness

theorem scalar_cube_difference_le {f g δ : ℝ} (hδ : 0 ≤ δ)
    (hf : |f| ≤ 1) (hg : |g| ≤ 1) (hd : |f - g| ≤ δ) :
    |f ^ 3 - g ^ 3| ≤ 3 * δ := by
  have hm : max |f| |g| ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ ((abs_nonneg f).trans (le_max_left _ _)) (max_le hf hg) 2).trans_eq
      (one_pow 2)
  have hb := mul_le_mul (mul_le_mul_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ 3)) hm
    (sq_nonneg _) (mul_nonneg hδ (by norm_num))
  exact (abs_pow_sub_pow_le f g 3).trans (by
    simpa only [Nat.reduceSub, Nat.cast_ofNat, mul_one, one_mul, mul_comm] using hb)

theorem scalar_acceleration_difference_le {f g G H v z w β κ B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hf : |f| ≤ 1) (hg : |g| ≤ 1)
    (hG : |G| ≤ B) (hH : |H| ≤ B) (hv : |v| ≤ B) (hβ : |β| ≤ 4)
    (hκ : |κ| ≤ δ) (hfg : |f - g| ≤ δ) (hGH : |G - H| ≤ δ)
    (hz : z + κ * v = G ^ 2 * f + β * f * (f ^ 2 - 1))
    (hw : w = H ^ 2 * g + β * g * (g ^ 2 - 1)) :
    |z - w| ≤ (B ^ 2 + 3 * B + 16) * δ := by
  have hGsq : |G ^ 2| ≤ B ^ 2 := by
    simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg G) hG 2
  have hsq : |G ^ 2 - H ^ 2| ≤ 2 * B * δ := by
    exact (abs_pow_sub_pow_le G H 2).trans (by
      simpa only [Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul (mul_le_mul_of_nonneg_right hGH zero_le_two) (max_le hG hH)
          ((abs_nonneg G).trans (le_max_left _ _)) (mul_nonneg hδ zero_le_two))
  have hpoly : |(f ^ 3 - g ^ 3) - (f - g)| ≤ 4 * δ := by
    nlinarith only [abs_sub (f ^ 3 - g ^ 3) (f - g), scalar_cube_difference_le hδ hf hg hfg, hfg]
  have hA : |G ^ 2 * (f - g)| ≤ B ^ 2 * δ := by
    simpa only [abs_mul] using mul_le_mul hGsq hfg (abs_nonneg _) (sq_nonneg B)
  have hBterm : |(G ^ 2 - H ^ 2) * g| ≤ 2 * B * δ := by
    simpa only [abs_mul, mul_one] using
      mul_le_mul hsq hg (abs_nonneg g) (mul_nonneg (mul_nonneg zero_le_two hB) hδ)
  have hC : |β * ((f ^ 3 - g ^ 3) - (f - g))| ≤ 16 * δ := by
    convert mul_le_mul hβ hpoly (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4) using 1
    · exact abs_mul _ _
    · ring
  have hV : |κ * v| ≤ δ * B := by
    simpa only [abs_mul] using mul_le_mul hκ hv (abs_nonneg v) hδ
  have heq : z - w = G ^ 2 * (f - g) + (G ^ 2 - H ^ 2) * g +
      β * ((f ^ 3 - g ^ 3) - (f - g)) - κ * v := by
    nlinarith only [hz, hw]
  rw [heq]
  nlinarith only [hA, hBterm, hC, hV,
    abs_add_le (G ^ 2 * (f - g)) ((G ^ 2 - H ^ 2) * g),
    abs_add_le (G ^ 2 * (f - g) + (G ^ 2 - H ^ 2) * g) (β * ((f ^ 3 - g ^ 3) - (f - g))),
    abs_sub (G ^ 2 * (f - g) + (G ^ 2 - H ^ 2) * g + β * ((f ^ 3 - g ^ 3) - (f - g))) (κ * v)]

end GiantVortex.RadialCompactness
end
