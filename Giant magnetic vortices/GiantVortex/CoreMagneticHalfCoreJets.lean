module

public import GiantVortex.CoreMagneticJetAlgebra
public import GiantVortex.CoreNormalizedJetBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharp magnetic value and first-jet errors on the half-core. -/

public section
namespace GiantVortex.RadialCore

theorem magnetic_errors_on_half_core {n R η a a' K Z : ℝ}
    (hn : 0 ≤ n) (hR : 1 ≤ R) (hη : 0 ≤ η) (hhalf : η ≤ R / 2)
    (hscale : n ≤ K * R ^ 2) (hZ : 0 ≤ Z)
    (hq0 : 0 ≤ a - (1 - (R - η) ^ 2 / R ^ 2))
    (hq : a - (1 - (R - η) ^ 2 / R ^ 2) ≤ Z / (R * (1 + η)))
    (hd : |a' + 2 * (R - η) / R ^ 2| ≤ Z / R) :
    |n / (R - η) * a - (2 * n / R ^ 2) * η| ≤
        2 * K * (η ^ 2 / R) + 2 * K * Z / (1 + η) ∧
    |n / (R - η) ^ 2 * a - n / (R - η) * a' - 2 * n / R ^ 2| ≤
        8 * K * (η / R) + 6 * K * Z := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hu : 0 < R - η := by linarith only [hR0,hhalf]
  have hw : 0 < 1 + η := by linarith only [hη]
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (hn.trans hscale) (sq_pos_of_pos hR0)
  have hk : n / R ^ 2 ≤ K := (div_le_iff₀ (sq_pos_of_pos hR0)).mpr hscale
  have ht : R / (R - η) ≤ 2 := (div_le_iff₀ hu).mpr (by linarith only [hhalf])
  have hRq : R * (a - (1 - (R - η) ^ 2 / R ^ 2)) ≤ Z / (1 + η) := by
    have h := mul_le_mul_of_nonneg_left hq hR0.le
    convert h using 1
    field_simp
  have hden : 1 ≤ R * (1 + η) := by nlinarith only [hR, mul_nonneg hR0.le hη]
  have hqZ : a - (1 - (R - η) ^ 2 / R ^ 2) ≤ Z := hq.trans ((div_le_iff₀ (mul_pos hR0 hw)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hden hZ]))
  have hdZ : |R * (a' + 2 * (R - η) / R ^ 2)| ≤ Z := by
    rw [abs_mul, abs_of_pos hR0]
    have h := (le_div_iff₀ hR0).mp hd
    nlinarith only [h]
  constructor
  · rw [magnetic_value_error_identity hR0.ne' hu.ne']
    have h := normalized_magnetic_value_le (div_nonneg hn (sq_nonneg R)) hk (div_nonneg hR0.le hu.le) ht
      (div_nonneg (sq_nonneg η) hR0.le) (mul_nonneg hR0.le hq0) hRq
    convert h using 1
    ring
  · rw [magnetic_first_error_identity hR0.ne' hu.ne']
    exact normalized_magnetic_first_le (div_nonneg hn (sq_nonneg R)) hk (div_nonneg hR0.le hu.le) ht
      (div_nonneg hη hR0.le) ((div_le_iff₀ hR0).mpr (by linarith only [hhalf,hR0])) hq0 hqZ hdZ

end GiantVortex.RadialCore
end
