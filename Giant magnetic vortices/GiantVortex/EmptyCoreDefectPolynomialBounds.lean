module

public import GiantVortex.EmptyCoreAffineDefectBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Polynomial forms of the explicit affine and first-jet errors. -/

public section
namespace GiantVortex.EmptyCore

theorem gauge_affine_defect_polynomial_bound {N R b A η : ℝ}
    (hN : 0 ≤ N) (hR : 0 < R) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hηR : η ≤ R / 2) (hq : N / R ^ 2 ≤ 2)
    (hb : |2 * N / R ^ 2 - b| ≤ A / R) :
    |N / (R - η) - N * (R - η) / R ^ 2 - b * η| ≤
      (A + 4) * (1 + η) ^ 2 / R := by
  apply (gauge_affine_defect_bound hN hR hη hηR hq hb).trans
  apply div_le_div_of_nonneg_right _ hR.le
  nlinarith only [hA, hη, sq_nonneg η, mul_nonneg hA hη,
    mul_nonneg hA (sq_nonneg η)]

theorem gauge_jet_affine_defect_polynomial_bound {N R b A η : ℝ}
    (hN : 0 ≤ N) (hR : 0 < R) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hηR : η ≤ R / 2) (hq : N / R ^ 2 ≤ 2)
    (hb : |2 * N / R ^ 2 - b| ≤ A / R) :
    |N / (R - η) ^ 2 + N / R ^ 2 - b| ≤ (A + 16) * (1 + η) / R := by
  apply (gauge_jet_affine_defect_bound hN hR hη hηR hq hb).trans
  apply div_le_div_of_nonneg_right _ hR.le
  nlinarith only [mul_nonneg hA hη]

end GiantVortex.EmptyCore
end
