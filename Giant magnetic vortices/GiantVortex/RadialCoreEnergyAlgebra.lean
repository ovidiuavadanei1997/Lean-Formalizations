module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The interior potential comparison used for the upper coarse radius bound. -/

public section
namespace GiantVortex.RadialCore

theorem inner_coefficient_bound {x R a : ℝ} (hR : 0 < R) (hx : 0 < x) (hxR : x ≤ R / 2)
    (ha : 1 - x ^ 2 / R ^ 2 ≤ a) : x ^ 2 ≤ R ^ 2 * a ^ 2 := by
  have hxsq := (sq_le_sq₀ hx.le (half_pos hR).le).mpr hxR
  have hquot : x ^ 2 / R ^ 2 ≤ 1 / 4 := (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by
    nlinarith only [hxsq])
  have haHalf : (1 : ℝ) / 2 ≤ a := by linarith only [ha, hquot]
  have hasq : (1 : ℝ) / 4 ≤ a ^ 2 := by nlinarith only [haHalf]
  have hprod := mul_le_mul_of_nonneg_left hasq (sq_nonneg R)
  nlinarith only [hxsq, hprod]

theorem potential_compensation {β n R x a φ : ℝ} (hβ : 0 ≤ β) (hn : 0 < n) (hx : 0 < x)
    (hcoef : x ^ 2 ≤ R ^ 2 * a ^ 2) :
    β / 2 * x ≤ β / 2 * x * (1 - φ ^ 2) ^ 2 +
      (β * R ^ 2 / n ^ 2) * (n ^ 2 / x * a ^ 2 * φ ^ 2) := by
  have hcomp : β * x * φ ^ 2 ≤ (β * R ^ 2 / n ^ 2) * (n ^ 2 / x * a ^ 2 * φ ^ 2) := by
    calc
      β * x * φ ^ 2 = (β * φ ^ 2 / x) * x ^ 2 := by field_simp
      _ ≤ (β * φ ^ 2 / x) * (R ^ 2 * a ^ 2) :=
        mul_le_mul_of_nonneg_left hcoef (div_nonneg (mul_nonneg hβ (sq_nonneg _)) hx.le)
      _ = (β * R ^ 2 / n ^ 2) * (n ^ 2 / x * a ^ 2 * φ ^ 2) := by field_simp
  have hrem : 0 ≤ β / 2 * x * φ ^ 4 :=
    mul_nonneg (mul_nonneg (div_nonneg hβ (by norm_num)) hx.le) (by positivity)
  nlinarith only [hcomp, hrem]

theorem le_scaled_sum {m g c p k t : ℝ} (hm : 0 ≤ m) (hg : 0 ≤ g)
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hk : 0 ≤ k) (ht : t ≤ p + k * c) :
    t ≤ (1 + k) * (m + g + c + p) := by
  nlinarith only [ht, hm, hg, hc, mul_nonneg hk (add_nonneg (add_nonneg hm hg) hp)]

end GiantVortex.RadialCore
end
