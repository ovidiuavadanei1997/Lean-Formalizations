module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recovering the weighted first-derivative error from value and slope errors. -/

public section
namespace GiantVortex

theorem weighted_scalar_jet_error {f fp g gp w A B F G R : ℝ}
    (hf : 0 < f) (hg : 0 < g) (hw : 1 ≤ w) (hR : 0 < R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hF : 0 ≤ F) (hgG : g ≤ G)
    (hslope : |-fp / f| ≤ B * w)
    (hdiff : |-fp / f - -gp / g| ≤ A / R * w ^ 2)
    (hvalue : |f - g| ≤ F / R * w ^ 3 * G) :
    |f - g| + w⁻¹ * |fp - gp| ≤ ((1 + B) * F + A) / R * w ^ 3 * G := by
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hG : 0 ≤ G := hg.le.trans hgG
  have hid : fp - gp = -(-fp / f) * (f - g) - (-fp / f - -gp / g) * g := by
    field_simp
    ring
  have hjet : |fp - gp| ≤ B * w * (F / R * w ^ 3 * G) + A / R * w ^ 2 * G := by
    rw [hid]
    calc
      _ ≤ |-(-fp / f) * (f - g)| + |(-fp / f - -gp / g) * g| := abs_sub _ _
      _ ≤ B * w * (F / R * w ^ 3 * G) + A / R * w ^ 2 * G := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hg]
        exact add_le_add (mul_le_mul hslope hvalue (abs_nonneg _) (by positivity))
          (mul_le_mul hdiff hgG hg.le (by positivity))
  have hbound := add_le_add hvalue (mul_le_mul_of_nonneg_left hjet (inv_nonneg.mpr hw0.le))
  have hsmall : A / R * w * G ≤ A / R * w ^ 3 * G := by
    apply mul_le_mul_of_nonneg_right _ hG
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hA hR.le)
    nlinarith only [hw, sq_nonneg (w - 1)]
  calc
    _ ≤ F / R * w ^ 3 * G +
      w⁻¹ * (B * w * (F / R * w ^ 3 * G) + A / R * w ^ 2 * G) := hbound
    _ = (1 + B) * F / R * w ^ 3 * G + A / R * w * G := by field_simp; ring
    _ ≤ ((1 + B) * F + A) / R * w ^ 3 * G := by
      calc
        _ ≤ (1 + B) * F / R * w ^ 3 * G + A / R * w ^ 3 * G := add_le_add le_rfl hsmall
        _ = _ := by ring

end GiantVortex
end
