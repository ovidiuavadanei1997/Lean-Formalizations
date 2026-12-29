module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Numerical estimates after normalizing the radius in the core. -/

public section
namespace GiantVortex.RadialCore

theorem normalized_magnetic_value_le {k t K y q D : ℝ}
    (hk : 0 ≤ k) (hkK : k ≤ K) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hy : 0 ≤ y) (hq : 0 ≤ q) (hqD : q ≤ D) :
    |k * t * (y + q)| ≤ 2 * K * y + 2 * K * D := by
  have hK : 0 ≤ K := hk.trans hkK
  have hD : 0 ≤ D := hq.trans hqD
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hk ht) (add_nonneg hy hq))]
  have hkt : k * t ≤ 2 * K := by nlinarith only [mul_le_mul hkK ht2 ht hK]
  calc
    k * t * (y + q) ≤ (2 * K) * (y + D) := mul_le_mul hkt (add_le_add le_rfl hqD) (add_nonneg hy hq) (by positivity)
    _ = 2 * K * y + 2 * K * D := by ring

theorem normalized_magnetic_first_le {k t K x q d D : ℝ}
    (hk : 0 ≤ k) (hkK : k ≤ K) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hq : 0 ≤ q) (hqD : q ≤ D) (hd : |d| ≤ D) :
    |k * t ^ 2 * ((2 - x) * x + q) - k * t * d| ≤ 8 * K * x + 6 * K * D := by
  have hK : 0 ≤ K := hk.trans hkK
  have hD : 0 ≤ D := hq.trans hqD
  have ht4 : t ^ 2 ≤ 4 := by nlinarith only [sq_nonneg (2 - t), mul_nonneg ht (sub_nonneg.mpr ht2)]
  have hkt : k * t ≤ 2 * K := by nlinarith only [mul_le_mul hkK ht2 ht hK]
  have hkt2 : k * t ^ 2 ≤ 4 * K := by nlinarith only [mul_le_mul hkK ht4 (sq_nonneg t) hK]
  have hfactor : 0 ≤ (2 - x) * x + q := add_nonneg (mul_nonneg (by linarith only [hx1]) hx) hq
  have hfactorle : (2 - x) * x + q ≤ 2 * x + D := by nlinarith only [sq_nonneg x,hqD]
  have hmain := mul_le_mul hkt2 hfactorle hfactor (show 0 ≤ 4 * K by positivity)
  have herr : |k * t * d| ≤ 2 * K * D := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hk ht)]
    exact mul_le_mul hkt hd (abs_nonneg _) (by positivity)
  have htriangle := abs_sub (k * t ^ 2 * ((2 - x) * x + q)) (k * t * d)
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hk (sq_nonneg t)) hfactor)] at htriangle
  nlinarith only [htriangle,hmain,herr]

end GiantVortex.RadialCore
end
