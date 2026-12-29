module

public import GiantVortex.CoreWKBWindowWeights
public import GiantVortex.RadialTrueOverlapNumeric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coarse symbol bounds deduced from the sharp value and genuine jet estimates. -/

public section
namespace GiantVortex.CoreWKB

theorem coarse_symbol_errors {K C x R b β p pp : ℝ}
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hx : 1 ≤ x) (hR : 2 * x ≤ R)
    (hb : 0 < b) (hblo : 1 ≤ K * b) (hbhi : b ≤ K)
    (hβ : 0 ≤ β) (hβ4 : β ≤ 4)
    (hv : |p - (b * x - β / (2 * b * x))| ≤ C * (1 / x ^ 3 + x ^ 2 / R))
    (hd : |pp - (b + β / (2 * b * x ^ 2))| ≤ C * (1 / x ^ 4 + x / R)) :
    |p - b * x| ≤ (C + 2 * K) * (1 / x + x ^ 2 / R) ∧ |pp| ≤ 3 * K + 2 * C := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hR0 : 0 < R := by linarith only [hx, hR]
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hbinv : 1 / b ≤ K := (div_le_iff₀ hb).2 hblo
  have hq : ∀ k : ℕ, β / (2 * b * x ^ k) ≤ 2 * K * (1 / x ^ k) := by
    intro k
    calc
      _ = (β / 2) * (1 / b) * (1 / x ^ k) := by ring
      _ ≤ 2 * K * (1 / x ^ k) := by gcongr; linarith only [hβ4]
  have hq1 : |β / (2 * b * x)| ≤ 2 * K * (1 / x) := by
    rw [abs_of_nonneg (by positivity)]
    simpa only [pow_one] using hq 1
  obtain ⟨_, _, h3, h4⟩ := window_inverse_bounds hx (le_refl x)
  have hxinv : 1 / x ≤ 1 := (div_le_one hx0).2 hx
  have hx2inv : 1 / x ^ 2 ≤ 1 := by
    simpa only [one_div_pow] using pow_le_one₀ (by positivity : 0 ≤ 1 / x) hxinv (n := 2)
  have hxR : x / R ≤ 1 := (div_le_one hR0).2 (by linarith only [hx0, hR])
  refine ⟨?_, ?_⟩
  · calc
      |p - b * x| = |(p - (b * x - β / (2 * b * x))) - β / (2 * b * x)| := congrArg abs (by ring)
      _ ≤ |p - (b * x - β / (2 * b * x))| + |β / (2 * b * x)| := abs_sub _ _
      _ ≤ C * (1 / x ^ 3 + x ^ 2 / R) + 2 * K * (1 / x) := add_le_add hv hq1
      _ ≤ C * (1 / x + x ^ 2 / R) + 2 * K * (1 / x + x ^ 2 / R) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) hC)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
      _ = _ := by ring
  · have herr : |pp - (b + β / (2 * b * x ^ 2))| ≤ 2 * C :=
      hd.trans (by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h4 hxR) hC])
    have hmodel : b + β / (2 * b * x ^ 2) ≤ 3 * K := by
      have hq2 := (hq 2).trans (mul_le_mul_of_nonneg_left hx2inv (by positivity : 0 ≤ 2 * K))
      linarith only [hbhi, hq2]
    calc
      |pp| = |(pp - (b + β / (2 * b * x ^ 2))) + (b + β / (2 * b * x ^ 2))| := congrArg abs (by ring)
      _ ≤ |pp - (b + β / (2 * b * x ^ 2))| + |b + β / (2 * b * x ^ 2)| := abs_add_le _ _
      _ = |pp - (b + β / (2 * b * x ^ 2))| + (b + β / (2 * b * x ^ 2)) := by
        rw [abs_of_nonneg (show 0 ≤ b + β / (2 * b * x ^ 2) by positivity)]
      _ ≤ 3 * K + 2 * C := by linarith only [herr, hmodel]

end GiantVortex.CoreWKB
end
