module

public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pointwise polynomial estimates for the two left-tail equations. -/

public section
namespace GiantVortex.NonlinearLeft

/-- The scalar source in both printed fixed-point equations. -/
@[expose] def scalarSource (β G φ h : ℝ) : ℝ :=
  (2 * G * h + h ^ 2 + β * φ ^ 2) * φ

/-- The magnetic source in both printed fixed-point equations. -/
@[expose] def magneticSource (G φ h : ℝ) : ℝ :=
  2 * (G + h) * φ ^ 2

theorem abs_mul_sub_mul_le {a b u v t : ℝ}
    (ha : |a| ≤ t) (hv : |v| ≤ t) :
    |a * b - u * v| ≤ t * (|b - v| + |a - u|) := by
  have hid : a * b - u * v = a * (b - v) + (a - u) * v := by ring
  calc
    |a * b - u * v| = |a * (b - v) + (a - u) * v| := congrArg abs hid
    _ ≤ |a * (b - v)| + |(a - u) * v| := abs_add_le _ _
    _ = |a| * |b - v| + |a - u| * |v| := by rw [abs_mul, abs_mul]
    _ ≤ t * |b - v| + |a - u| * t := add_le_add
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    _ = _ := by ring

theorem abs_triple_sub_triple_le {a b c u v z t : ℝ}
    (ha : |a| ≤ t) (hb : |b| ≤ t) (hv : |v| ≤ t) (hz : |z| ≤ t) :
    |a * b * c - u * v * z| ≤
      t ^ 2 * (|a - u| + |b - v| + |c - z|) := by
  have hid : a * b * c - u * v * z = a * b * (c - z) + (a * b - u * v) * z := by ring
  calc
    |a * b * c - u * v * z| = |a * b * (c - z) + (a * b - u * v) * z| := congrArg abs hid
    _ ≤ |a * b * (c - z)| + |(a * b - u * v) * z| := abs_add_le _ _
    _ = (|a| * |b|) * |c - z| + |a * b - u * v| * |z| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ (t * t) * |c - z| + (t * (|b - v| + |a - u|)) * t := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)) (abs_nonneg _))
      (mul_le_mul (abs_mul_sub_mul_le ha hv) hz (abs_nonneg _)
        (mul_nonneg ((abs_nonneg _).trans ha) (add_nonneg (abs_nonneg _) (abs_nonneg _))))
    _ = _ := by ring

theorem scalarSource_sub_bound {β G φ h ψ k t : ℝ}
    (hφ : |φ| ≤ t) (hh : |h| ≤ t) (hψ : |ψ| ≤ t) (hk : |k| ≤ t) :
    |scalarSource β G φ h - scalarSource β G ψ k| ≤
      (2 * |G| * t + (3 + 3 * |β|) * t ^ 2) * (|φ - ψ| + |h - k|) := by
  have hid : scalarSource β G φ h - scalarSource β G ψ k =
      (2 * G * (h * φ - k * ψ) + (h * h * φ - k * k * ψ)) +
        β * (φ * φ * φ - ψ * ψ * ψ) := by unfold scalarSource; ring
  have htri := (abs_add_le (2 * G * (h * φ - k * ψ) + (h * h * φ - k * k * ψ))
    (β * (φ * φ * φ - ψ * ψ * ψ))).trans
    (add_le_add (abs_add_le (2 * G * (h * φ - k * ψ)) (h * h * φ - k * k * ψ)) le_rfl)
  have hb := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (abs_mul_sub_mul_le (b := φ) (u := k) hh hψ) (abs_nonneg (2 * G)))
      (abs_triple_sub_triple_le (c := φ) (u := k) hh hh hk hψ))
    (mul_le_mul_of_nonneg_left (abs_triple_sub_triple_le (c := φ) (u := ψ) hφ hφ hψ hψ) (abs_nonneg β))
  simp only [hid, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at htri hb ⊢
  nlinarith only [htri, hb,
    mul_nonneg (sq_nonneg t) (abs_nonneg (φ - ψ)),
    mul_nonneg (sq_nonneg t) (abs_nonneg (h - k)),
    mul_nonneg (abs_nonneg β) (mul_nonneg (sq_nonneg t) (abs_nonneg (h - k)))]

theorem magneticSource_sub_bound {G φ h ψ k t : ℝ}
    (hφ : |φ| ≤ t) (hh : |h| ≤ t) (hψ : |ψ| ≤ t) :
    |magneticSource G φ h - magneticSource G ψ k| ≤
      (4 * |G| * t + 6 * t ^ 2) * (|φ - ψ| + |h - k|) := by
  have hid : magneticSource G φ h - magneticSource G ψ k =
      2 * G * (φ * φ - ψ * ψ) + 2 * (h * φ * φ - k * ψ * ψ) := by
    unfold magneticSource; ring
  have hb := add_le_add
    (mul_le_mul_of_nonneg_left (abs_mul_sub_mul_le (b := φ) (u := ψ) hφ hψ) (abs_nonneg (2 * G)))
    (mul_le_mul_of_nonneg_left (abs_triple_sub_triple_le (c := φ) (u := k) hh hφ hψ hψ) (abs_nonneg (2 : ℝ)))
  have htri := abs_add_le (2 * G * (φ * φ - ψ * ψ)) (2 * (h * φ * φ - k * ψ * ψ))
  simp only [hid, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at htri hb ⊢
  nlinarith only [htri, hb,
    mul_nonneg (sq_nonneg t) (abs_nonneg (φ - ψ)),
    mul_nonneg (sq_nonneg t) (abs_nonneg (h - k)),
    mul_nonneg (mul_nonneg (abs_nonneg G) ((abs_nonneg φ).trans hφ)) (abs_nonneg (h - k))]

end GiantVortex.NonlinearLeft
end
