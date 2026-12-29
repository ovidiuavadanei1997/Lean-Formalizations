module

public import GiantVortex.EmptyCoreDefectPolynomialBounds
public import GiantVortex.EmptyCoreHalfWindowBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The value defect relative to the Weber coefficient, with explicit error input. -/

public section
namespace GiantVortex.EmptyCore

theorem potential_weber_defect_bound {N R b A η : ℝ}
    (hN : 0 ≤ N) (hR : 2 ≤ R) (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hA : 0 ≤ A) (hη : 0 ≤ η) (hηR : η ≤ R / 2)
    (hq : N / R ^ 2 ≤ 2) (hb : |2 * N / R ^ 2 - b| ≤ A / R) :
    |((N / (R - η) - N * (R - η) / R ^ 2) ^ 2 - b ^ 2 -
      1 / (4 * (R - η) ^ 2)) - (b ^ 2 * η ^ 2 - b ^ 2)| ≤
      (8 * A + 33) * (1 + η) ^ 3 / R := by
  have hRp : 0 < R := by linarith only [hR]
  have hu : 1 ≤ R - η := by linarith only [hR, hηR]
  have hup : 0 < R - η := lt_of_lt_of_le zero_lt_one hu
  have hP := gauge_affine_defect_polynomial_bound hN hRp hA hη hηR hq hb
  obtain ⟨hg0, hg⟩ := half_window_gauge_bounds hN hR hη hηR hq
  have hsum : |N / (R - η) - N * (R - η) / R ^ 2 + b * η| ≤ 8 * (1 + η) := by
    rw [abs_of_nonneg (add_nonneg hg0 (mul_nonneg hb0 hη))]
    have hh := mul_le_mul_of_nonneg_right hb2 hη
    linarith only [hg, hh]
  have hc : 1 / (4 * (R - η) ^ 2) ≤ 1 / R := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * (R - η) ^ 2) hRp).mpr
    nlinarith only [hu, hηR, sq_nonneg (R - η - 1)]
  rw [potential_weber_defect]
  have hprod := mul_le_mul hP hsum (abs_nonneg _)
    (show 0 ≤ (A + 4) * (1 + η) ^ 2 / R by positivity)
  have hpow : 1 ≤ (1 + η) ^ 3 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (show 1 ≤ 1 + η by linarith) 3
  calc
    _ ≤ |(N / (R - η) - N * (R - η) / R ^ 2 - b * η) *
        (N / (R - η) - N * (R - η) / R ^ 2 + b * η)| +
        |1 / (4 * (R - η) ^ 2)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le
        ((N / (R - η) - N * (R - η) / R ^ 2 - b * η) *
          (N / (R - η) - N * (R - η) / R ^ 2 + b * η)) 0
        (1 / (4 * (R - η) ^ 2)))
    _ ≤ (A + 4) * (1 + η) ^ 2 / R * (8 * (1 + η)) + 1 / R := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 / (4 * (R - η) ^ 2) by positivity)]
      exact add_le_add hprod hc
    _ = (8 * (A + 4) * (1 + η) ^ 3 + 1) / R := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hRp.le
      nlinarith only [hpow]

end GiantVortex.EmptyCore
end
