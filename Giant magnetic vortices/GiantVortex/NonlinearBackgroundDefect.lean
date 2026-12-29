module

public import GiantVortex.NonlinearLeftPolynomialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact source defects caused by the affine magnetic background. Each
defect contains two small profile factors. -/

public section
namespace GiantVortex.NonlinearLeft

theorem source_background_difference (β G Gm φ h : ℝ) :
    scalarSource β G φ h-scalarSource β Gm φ h = 2*(G-Gm)*h*φ ∧
    magneticSource G φ h-magneticSource Gm φ h = 2*(G-Gm)*φ^2 := by
  constructor <;> simp only [scalarSource,magneticSource] <;> ring

theorem source_background_weighted_bound {β G Gm φ h a b r w W : ℝ}
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hr : 0 ≤ r) (hw : 0 ≤ w) (hW : w ≤ W)
    (hG : |G-Gm| ≤ a*b^2) (hφ : |φ| ≤ r*w) (hh : |h| ≤ r*w) :
    |scalarSource β G φ h-scalarSource β Gm φ h| ≤ (2*a*r^2*W)*(b^3*w) ∧
    |magneticSource G φ h-magneticSource Gm φ h| ≤ (2*a*r^2*W)*(b^3*w) := by
  have htw : 0 ≤ r*w := mul_nonneg hr hw
  have hsmall : b^2*w^2 ≤ b^3*(W*w) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW hw) (sq_nonneg b)
    have h2 := mul_le_mul_of_nonneg_right hb
      (mul_nonneg (sq_nonneg b) (mul_nonneg (hw.trans hW) hw))
    nlinarith only [h1,h2]
  have hfinish : (2*(a*b^2))*(r*w)*(r*w) ≤ (2*a*r^2*W)*(b^3*w) := by
    have hh := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2*a*r^2 by positivity)
    convert hh using 1 <;> ring
  have hcoef : |2*(G-Gm)| ≤ 2*(a*b^2) := by
    simpa only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] using
      mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · rw [(source_background_difference β G Gm φ h).1,abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul hcoef hh (abs_nonneg _) (by positivity)) hφ
      (abs_nonneg _) (by positivity)).trans hfinish
  · rw [(source_background_difference β G Gm φ h).2,abs_mul,abs_pow]
    have hh := mul_le_mul hcoef (pow_le_pow_left₀ (abs_nonneg φ) hφ 2)
      (sq_nonneg |φ|) (by positivity : 0 ≤ 2*(a*b^2))
    exact hh.trans (by simpa only [pow_two (r*w),mul_assoc] using hfinish)

end GiantVortex.NonlinearLeft
end
