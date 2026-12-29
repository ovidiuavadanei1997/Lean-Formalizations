module

public import GiantVortex.GaussianPolynomialAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical Gaussian comparisons for full-core scalar estimates. -/

public section
namespace GiantVortex.RadialCore

theorem gaussian_le_of_distance_and_rate {c d x y : ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-d * y ^ 2) ≤ Real.exp (-c * x ^ 2) := by
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  have hprod := mul_le_mul hcd hsq (sq_nonneg x) (hc.trans hcd)
  exact Real.exp_le_exp.mpr (by nlinarith only [hprod])

theorem exists_polynomial_radius_gaussian_bound (C κ : ℝ)
    (hC : 0 < C) (hκ : 0 < κ) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 0 ≤ R → ∀ M : ℝ,
      0 ≤ M → M ≤ R →
      C * R ^ 5 * Real.exp (-κ * R ^ 2 / 16) ≤
        D * Real.exp (-(κ / 32) * M ^ 2) := by
  obtain ⟨D, hD, hbound⟩ := GaussianPolynomialAbsorption.exists_slower_gaussian_bound 5 (c := κ / 16) (d := κ / 32) hC (by linarith only [hκ])
  refine ⟨D, hD, ?_⟩
  intro R hR M hM hMR
  have hsqrt : R ≤ Real.sqrt (1 + R ^ 2) := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg R])
  have hpow : R ^ 5 ≤ Real.sqrt (1 + R ^ 2) ^ 5 := pow_le_pow_left₀ hR hsqrt 5
  have hfirst := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (Real.exp_pos (-κ * R ^ 2 / 16)).le
  have heq : -κ * R ^ 2 / 16 = -(κ / 16) * R ^ 2 := by ring
  rw [heq] at hfirst
  have hsecond := (hfirst.trans (hbound R)).trans (mul_le_mul_of_nonneg_left (gaussian_le_of_distance_and_rate (show 0 ≤ κ / 32 by positivity) le_rfl hM hMR) hD.le)
  simpa only [heq] using hsecond

end GiantVortex.RadialCore
end
