module

public import GiantVortex.InterfaceWKBGaussianData
public import GiantVortex.InterfaceWKBSymbol
public import GiantVortex.GaussianPolynomialAbsorption
public import GiantVortex.MomentumAffineError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform affine comparison of the actual limiting momentum. -/

public section
open Set Real
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_momentum_affine_error
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ K A : ℝ, 0 < K ∧ 0 < A ∧ ∀ β ∈ J, ∀ η : ℝ, 2 ≤ η →
      let p := sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
      0 < p ∧ η ≤ K * p ∧ η * |p - sqrt (β : ℝ) * η| ≤ A := by
  obtain ⟨k, c, C, hk, hc, hC, hdata⟩ := exists_uniform_gaussian_data J hJ
  refine ⟨2 / k, 4 / k + C * (exp c / c), by positivity, by positivity, ?_⟩
  intro β hβ η hη p
  have hd := hdata β hβ η ((by norm_num : (1 : ℝ) ≤ 2).trans hη)
  have hp := momentum_bounds β.property.1 hη (inward_gamma_linear_lower β η)
  have hscale : η ≤ 2 / k * p := by
    simpa only [div_mul_eq_mul_div] using
      (le_div_iff₀ hk).mpr (show η * k ≤ 2 * p by linarith only [hd.2, hp.2.1])
  have hGaussian : η * exp (-c * η ^ 2) ≤ exp c / c := calc
    _ ≤ sqrt (1 + η ^ 2) * exp (-c * η ^ 2) :=
      mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by linarith)) (exp_pos _).le
    _ ≤ _ := by simpa only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] using
      GaussianPolynomialAbsorption.sqrt_polynomial_mul_gaussian_le 1 hc η
  have hraw : |(interfaceOrbit β).2 (-η) - sqrt (β : ℝ) * η| ≤ C * exp (-c * η ^ 2) := by
    linarith only [hd.1, abs_nonneg ((interfaceOrbit β).1 (-η)),
      abs_nonneg (deriv (interfaceOrbit β).1 (-η)), abs_nonneg (deriv (interfaceOrbit β).2 (-η) + sqrt (β : ℝ))]
  have he : η * |(interfaceOrbit β).2 (-η) - sqrt (β : ℝ) * η| ≤ C * (exp c / c) := by
    nlinarith only [mul_le_mul_of_nonneg_left hraw (zero_le_two.trans hη),
      mul_le_mul_of_nonneg_left hGaussian hC.le]
  exact ⟨sqrt_pos.mpr hp.1, hscale,
    (momentum_affine_error (sqrt_nonneg _) ((interfaceOrbit_characterization β).2.1 (-η)).2.2.2.1.le
      β.property.1.le (zero_le_two.trans hη) hk hd.2 (sq_sqrt hp.1.le) he).trans
      (add_le_add (div_le_div_of_nonneg_right β.property.2.le hk.le) le_rfl)⟩

end GiantVortex.InterfaceWKB
end
