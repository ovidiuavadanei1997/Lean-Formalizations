module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative transport of the Weber logarithmic derivative. -/

public section
namespace GiantVortex

theorem weber_scaled_slope_error {ν σ m a η q : ℝ}
    (hm : 0 < m) (hmν : m ≤ ν) (hσ : 0 < σ) (hscale : σ ^ 2 = 2 * ν)
    (hη : 1 ≤ η) (ha : |a| ≤ 1) (hac : |a * (a - 1)| ≤ 1)
    (hraw : |q - (a / (-σ * η) - (-σ * η) / 2)| ≤
      18 * |a * (a - 1)| / (5 * |(-σ * η)| ^ 3)) :
    |σ * q - ν * η| ≤ 1 + 2 / m := by
  have hν : 0 < ν := hm.trans_le hmν
  have hη0 : 0 < η := zero_lt_one.trans_le hη
  have hη3 : 1 ≤ η ^ 3 := one_le_pow₀ hη
  have hpoly : m ≤ ν * η ^ 3 := hmν.trans (le_mul_of_one_le_right hν.le hη3)
  have hden : 0 < 5 * (σ * η) ^ 3 := by positivity
  have hraw' : |q - (a / (-σ * η) - (-σ * η) / 2)| ≤
      18 / (5 * (σ * η) ^ 3) := by
    calc
      _ ≤ 18 * |a * (a - 1)| / (5 * |(-σ * η)| ^ 3) := hraw
      _ ≤ 18 / (5 * |(-σ * η)| ^ 3) :=
        div_le_div_of_nonneg_right (by linarith only [hac]) (by positivity)
      _ = _ := by rw [abs_mul, abs_neg, abs_of_pos hσ, abs_of_pos hη0]
  have hmul := mul_le_mul_of_nonneg_left hraw' hσ.le
  have hid : σ * q - ν * η =
      σ * (q - (a / (-σ * η) - (-σ * η) / 2)) - a / η := by
    field_simp
    nlinarith only [hscale]
  have hsize : σ * (18 / (5 * (σ * η) ^ 3)) = 9 / (5 * ν * η ^ 3) := by
    field_simp
    nlinarith only [hscale]
  have htail : 9 / (5 * ν * η ^ 3) ≤ 2 / m := by
    apply (div_le_div_iff₀ (by positivity) hm).mpr
    nlinarith only [hpoly, hm]
  have haη : |a / η| ≤ 1 := by
    rw [abs_div, abs_of_pos hη0]
    exact (div_le_iff₀ hη0).mpr (by simpa only [one_mul] using ha.trans hη)
  rw [hid]
  calc
    _ ≤ |σ * (q - (a / (-σ * η) - (-σ * η) / 2))| + |a / η| := abs_sub _ _
    _ ≤ σ * (18 / (5 * (σ * η) ^ 3)) + 1 := by
      rw [abs_mul, abs_of_pos hσ]
      exact add_le_add hmul haη
    _ ≤ 1 + 2 / m := by rw [hsize]; linarith only [htail]

end GiantVortex
end
