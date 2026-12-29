module

public import GiantVortex.CoreWKBWindowWeights
public import GiantVortex.RadialTrueOverlapNumeric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalizing the symbol errors by the positive symbol on a moving window. -/

public section
namespace GiantVortex.CoreWKB

theorem normalized_overlap_errors {K L M R x p v e : ℝ}
    (hK : 0 ≤ K) (hL : 1 ≤ L) (hx : L ≤ x) (hxM : x ≤ M) (hR : 0 < R)
    (hp : 0 < p) (hscale : x ≤ K * p)
    (hv : |v| ≤ K * (1 / x + x ^ 2 / R))
    (he : |e| ≤ K * (1 / x ^ 3 + x ^ 2 / R)) :
    |v| / p ≤ K ^ 2 * (1 / L ^ 2 + M ^ 3 / R) ∧
      |e| / p ≤ K ^ 2 * (1 / L ^ 2 + M ^ 3 / R) := by
  have hx0 : 0 < x := zero_lt_one.trans_le (hL.trans hx)
  have hi := RadialTrueOverlap.inverse_scaled hx0 hp hscale
  obtain ⟨h2, h4, _, _⟩ := window_inverse_bounds hL hx
  have hxR := (window_radius_bounds hL hx hxM hR).1
  constructor
  · calc
      |v| / p = |v| * (1 / p) := by ring
      _ ≤ (K * (1 / x + x ^ 2 / R)) * (K * (1 / x)) :=
        mul_le_mul hv hi (by positivity) (by positivity)
      _ = K ^ 2 * (1 / x ^ 2 + x / R) := by field_simp
      _ ≤ K ^ 2 * (1 / L ^ 2 + M ^ 3 / R) :=
        mul_le_mul_of_nonneg_left (add_le_add h2 hxR) (sq_nonneg K)
  · calc
      |e| / p = |e| * (1 / p) := by ring
      _ ≤ (K * (1 / x ^ 3 + x ^ 2 / R)) * (K * (1 / x)) :=
        mul_le_mul he hi (by positivity) (by positivity)
      _ = K ^ 2 * (1 / x ^ 4 + x / R) := by field_simp
      _ ≤ K ^ 2 * (1 / L ^ 2 + M ^ 3 / R) :=
        mul_le_mul_of_nonneg_left (add_le_add h4 hxR) (sq_nonneg K)

end GiantVortex.CoreWKB
end
