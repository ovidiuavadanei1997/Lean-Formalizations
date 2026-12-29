module

public import GiantVortex.EmptyCoreAffineDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary defect estimates with explicit coefficient error and radius dependence. -/

public section
namespace GiantVortex.EmptyCore

theorem gauge_affine_defect_bound {N R b A η : ℝ} (hN : 0 ≤ N) (hR : 0 < R)
    (hη : 0 ≤ η) (hηR : η ≤ R / 2) (hq : N / R ^ 2 ≤ 2)
    (hb : |2 * N / R ^ 2 - b| ≤ A / R) :
    |N / (R - η) - N * (R - η) / R ^ 2 - b * η| ≤
      (A * η + 4 * η ^ 2) / R := by
  have hu : 0 < R - η := by linarith only [hR, hηR]
  have hq0 : 0 ≤ N / R ^ 2 := by positivity
  rw [gauge_affine_defect N R b η hR.ne' hu.ne']
  have hratio : (N / R ^ 2) / (R - η) ≤ 4 / R := by
    apply (div_le_div_iff₀ hu hR).mpr
    have hh := mul_le_mul_of_nonneg_right hq hR.le
    linarith only [hh, hηR]
  have hrem : N / R ^ 2 * η ^ 2 / (R - η) ≤ 4 * η ^ 2 / R := by
    have hh := mul_le_mul_of_nonneg_left hratio (sq_nonneg η)
    convert hh using 1 <;> ring
  calc
    _ ≤ |(2 * N / R ^ 2 - b) * η| + |N / R ^ 2 * η ^ 2 / (R - η)| := abs_add_le _ _
    _ = |2 * N / R ^ 2 - b| * η + N / R ^ 2 * η ^ 2 / (R - η) := by
      rw [abs_mul, abs_of_nonneg hη,
        abs_of_nonneg (show 0 ≤ N / R ^ 2 * η ^ 2 / (R - η) by positivity)]
    _ ≤ (A / R) * η + 4 * η ^ 2 / R :=
      add_le_add (mul_le_mul_of_nonneg_right hb hη) hrem
    _ = _ := by ring

theorem gauge_jet_affine_defect_bound {N R b A η : ℝ} (hN : 0 ≤ N) (hR : 0 < R)
    (hη : 0 ≤ η) (hηR : η ≤ R / 2) (hq : N / R ^ 2 ≤ 2)
    (hb : |2 * N / R ^ 2 - b| ≤ A / R) :
    |N / (R - η) ^ 2 + N / R ^ 2 - b| ≤ (A + 16 * η) / R := by
  have hu : 0 < R - η := by linarith only [hR, hηR]
  have hq0 : 0 ≤ N / R ^ 2 := by positivity
  have hfactor : 0 ≤ 2 * R - η := by linarith only [hu, hR]
  rw [gauge_jet_affine_defect N R b η hR.ne' hu.ne']
  have hscale : N / R ^ 2 * (2 * R - η) / (R - η) ^ 2 ≤ 16 / R := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hu) hR).mpr
    have h1 := mul_le_mul_of_nonneg_right hq (mul_nonneg hfactor hR.le)
    have h2 : R ^ 2 ≤ 4 * (R - η) ^ 2 := by
      nlinarith only [sq_nonneg (R - 2 * η),
        mul_nonneg hR.le (by linarith only [hηR] : 0 ≤ R - 2 * η)]
    have h3 := mul_nonneg hR.le hη
    nlinarith only [h1, h2, h3]
  have hrem : N / R ^ 2 * η * (2 * R - η) / (R - η) ^ 2 ≤ 16 * η / R := by
    have hh := mul_le_mul_of_nonneg_left hscale hη
    convert hh using 1 <;> ring
  calc
    _ ≤ |2 * N / R ^ 2 - b| + |N / R ^ 2 * η * (2 * R - η) / (R - η) ^ 2| :=
      abs_add_le _ _
    _ = |2 * N / R ^ 2 - b| + N / R ^ 2 * η * (2 * R - η) / (R - η) ^ 2 := by
      rw [abs_of_nonneg (show 0 ≤ N / R ^ 2 * η * (2 * R - η) / (R - η) ^ 2 by positivity)]
    _ ≤ A / R + 16 * η / R := add_le_add hb hrem
    _ = _ := by ring

end GiantVortex.EmptyCore
end
