module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Linear growth from the uniformly bounded Weber slope error. -/

public section
namespace GiantVortex

theorem weber_slope_growth {m ν η q B : ℝ}
    (hm : 0 < m) (hmν : m ≤ ν) (hν2 : ν ≤ 2)
    (hB : 0 ≤ B) (hη : 1 ≤ η) (hlarge : 2 * B / m ≤ η)
    (herr : |q - ν * η| ≤ B) :
    m / 4 * (1 + η) ≤ q ∧ |q| ≤ (2 + B) * (1 + η) := by
  have hη0 : 0 ≤ η := zero_le_one.trans hη
  have hBl : 2 * B ≤ m * η := by
    have hh := (div_le_iff₀ hm).mp hlarge
    linarith only [hh]
  obtain ⟨hlo, hhi⟩ := abs_le.mp herr
  have hmη := mul_le_mul_of_nonneg_right hmν hη0
  have hνhi := mul_le_mul_of_nonneg_right hν2 hη0
  have hlow : m / 4 * (1 + η) ≤ q := by nlinarith only [hlo, hmη, hBl, hη, hm]
  refine ⟨hlow, ?_⟩
  rw [abs_of_nonneg ((by positivity : 0 ≤ m / 4 * (1 + η)).trans hlow)]
  nlinarith only [hhi, hνhi, hB, hη0]

end GiantVortex
end
