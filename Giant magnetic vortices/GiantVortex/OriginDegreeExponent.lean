module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-! The degree-dependent integer power used in the manuscript's origin estimate. -/

public section
namespace GiantVortex.RadialOrigin

theorem degree_origin_exponent_bounds {n : ℕ} (hn : 6 ≤ n) :
    (2 : ℝ) ≤ (n / 3 : ℕ) ∧
      (n : ℝ) / 6 ≤ (n / 3 : ℕ) ∧ (n / 3 : ℕ) ≤ (n : ℝ) / 3 := by
  exact ⟨by exact_mod_cast (show 2 ≤ n / 3 by omega),
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr
      (by exact_mod_cast (show n ≤ n / 3 * 6 by omega)),
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
      (by exact_mod_cast (show n / 3 * 3 ≤ n by omega))⟩

end GiantVortex.RadialOrigin
end
