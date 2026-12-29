module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A coefficient upper bound and the Riccati error give linear slope growth. -/

public section
namespace GiantVortex

theorem scalar_slope_linear_upper {q V w H P : ℝ}
    (hw : 1 ≤ w) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hV : V ≤ P * w ^ 2)
    (herr : |q - Real.sqrt V| ≤ H * Real.sqrt V / w) :
    |q| ≤ (1 + H) * Real.sqrt P * w := by
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hπ : 0 ≤ Real.sqrt V := Real.sqrt_nonneg _
  have hπP : Real.sqrt V ≤ Real.sqrt P * w := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hP]
    exact hV
  have hfrac : H * Real.sqrt V / w ≤ H * Real.sqrt V :=
    (div_le_iff₀ hw0).mpr (le_mul_of_one_le_right (mul_nonneg hH hπ) hw)
  have habs : |q| ≤ |q - Real.sqrt V| + Real.sqrt V := by
    have hh := abs_sub_le q (Real.sqrt V) 0
    simpa only [sub_zero, abs_of_nonneg hπ] using hh
  have hh := habs.trans (add_le_add (herr.trans hfrac) le_rfl)
  have hm := mul_le_mul_of_nonneg_left hπP (show 0 ≤ 1 + H by positivity)
  nlinarith only [hh, hm]

end GiantVortex
end
