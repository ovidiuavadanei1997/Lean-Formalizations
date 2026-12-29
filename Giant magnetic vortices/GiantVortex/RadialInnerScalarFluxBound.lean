module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A scalar flux bound retaining the normalized endpoint amplitude. -/

public section
namespace GiantVortex.RadialOrigin

theorem scalar_flux_abs_le_of_caps_and_linear_bound {N β B r a φ A : ℝ}
    (hβ : 0 ≤ β) (hβB : β ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hA : 0 ≤ A) (hlinear : φ ≤ A * r) :
    |N ^ 2 / r * a ^ 2 * φ + β * r * φ * (φ ^ 2 - 1)| ≤
      (N ^ 2 + B) * A := by
  have hB : 0 ≤ B := hβ.trans hβB
  have haSq : a ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ ha0 zero_le_one).mpr ha1
  have hφSq : φ ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hφ0 zero_le_one).mpr hφ1
  have hrSq : r ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hr.le zero_le_one).mpr hr1
  have hfrac : φ / r ≤ A := (div_le_iff₀ hr).mpr hlinear
  have hbase : a ^ 2 * (φ / r) ≤ A := by
    simpa only [one_mul] using mul_le_mul haSq hfrac (div_nonneg hφ0 hr.le) zero_le_one
  have hfirst : N ^ 2 / r * a ^ 2 * φ ≤ N ^ 2 * A := calc
    _ = N ^ 2 * (a ^ 2 * (φ / r)) := by ring
    _ ≤ N ^ 2 * A := mul_le_mul_of_nonneg_left hbase (sq_nonneg N)
  have hfirst0 : 0 ≤ N ^ 2 / r * a ^ 2 * φ :=
    mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg N) hr.le) (sq_nonneg a)) hφ0
  have hpot0 : 0 ≤ β * r * φ := mul_nonneg (mul_nonneg hβ hr.le) hφ0
  have hupper : β * r * φ * (φ ^ 2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpot0 (sub_nonpos.mpr hφSq)
  have hlower : -(β * r * φ) ≤ β * r * φ * (φ ^ 2 - 1) := by
    nlinarith only [mul_nonneg hpot0 (sq_nonneg φ)]
  have hrφ : r * φ ≤ A := by
    nlinarith only [mul_le_mul_of_nonneg_left hlinear hr.le, mul_le_mul_of_nonneg_left hrSq hA]
  have hβrφ : β * r * φ ≤ B * A := by
    nlinarith only [mul_le_mul_of_nonneg_left hrφ hβ, mul_le_mul_of_nonneg_right hβB hA]
  apply abs_le.mpr
  constructor
  · nlinarith only [hfirst0, hlower, hβrφ, mul_nonneg (sq_nonneg N) hA]
  · nlinarith only [hfirst, hupper, mul_nonneg hB hA]

end GiantVortex.RadialOrigin
end
