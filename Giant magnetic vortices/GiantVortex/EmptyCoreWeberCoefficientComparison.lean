module

public import GiantVortex.EmptyCoreWeberCoefficientBound
public import GiantVortex.EmptyCoreWeberCoefficientJetBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint value and weighted derivative coefficient comparison. The coefficient
localization hypothesis remains explicit in this generic analytic helper. -/

public section
namespace GiantVortex.EmptyCore

theorem potential_weber_coefficient_comparison {N R b A η : ℝ}
    (hN : 0 ≤ N) (hR : 2 ≤ R) (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hA : 0 ≤ A) (hη : 0 ≤ η) (hηR : η ≤ R / 2)
    (hq : N / R ^ 2 ≤ 2) (hb : |2 * N / R ^ 2 - b| ≤ A / R) :
    let E : ℝ → ℝ := fun t => ((N / (R - t) - N * (R - t) / R ^ 2) ^ 2 - b ^ 2 -
      1 / (4 * (R - t) ^ 2)) - (b ^ 2 * t ^ 2 - b ^ 2)
    |E η| + (1 + η)⁻¹ * |deriv E η| ≤ (32 * A + 178) * (1 + η) ^ 3 / R := by
  intro E
  have hRp : 0 < R := by linarith only [hR]
  have hw : 0 < 1 + η := by linarith only [hη]
  have hv : |E η| ≤ (8 * A + 33) * (1 + η) ^ 3 / R :=
    potential_weber_defect_bound hN hR hb0 hb2 hA hη hηR hq hb
  have hd : |deriv E η| ≤ (24 * A + 145) * (1 + η) ^ 2 / R :=
    potential_weber_defect_deriv_bound hN hR hb0 hb2 hA hη hηR hq hb
  have hh := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hw.le)
  have heq : (1 + η)⁻¹ * ((24 * A + 145) * (1 + η) ^ 2 / R) =
      (24 * A + 145) * (1 + η) / R := by
    field_simp [hw.ne']
  rw [heq] at hh
  have hwp : 1 + η ≤ (1 + η) ^ 3 := by
    have hs : 1 ≤ (1 + η) ^ 2 := by nlinarith only [hη, sq_nonneg η]
    have ht := mul_le_mul_of_nonneg_left hs hw.le
    nlinarith only [ht]
  have hj := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hwp (by positivity : 0 ≤ 24 * A + 145)) hRp.le)
  apply (add_le_add hv (hh.trans hj)).trans_eq
  ring

end GiantVortex.EmptyCore
end
