module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Numeric reciprocal-power consequences of the linear symbol lower bound. -/

public section
namespace GiantVortex.RadialFiniteWeber

theorem reciprocal_power_le {η p K : ℝ} (hη : 0 < η) (hp : 0 < p)
    (hscale : η ≤ K * p) (k : ℕ) :
    1 / p ^ k ≤ K ^ k / η ^ k := by
  apply (div_le_div_iff₀ (pow_pos hp k) (pow_pos hη k)).mpr
  simpa only [one_mul, mul_pow] using pow_le_pow_left₀ hη.le hscale k

end GiantVortex.RadialFiniteWeber
end
