module

public import GiantVortex.HyperbolicLaplaceBounds

/-! Integrable hyperbolic moments for differentiation of Laplace integrals. -/

public section
open Set Filter MeasureTheory
namespace GiantVortex.HyperbolicLaplace

theorem cosh_pow_le_exp (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.cosh t ^ k ≤ Real.exp ((k : ℝ) * t) :=
  (pow_le_pow_left₀ (Real.cosh_pos t).le (cosh_le_exp_nonneg ht) k).trans_eq
    (Real.exp_nat_mul t k).symm

theorem integrable_cosh_pow_exp {x : ℝ} (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.cosh t ^ k * Real.exp (-x * Real.cosh t))
      (Ioi 0) := by
  refine (integrable_exp_cosh_mul_exp hx (k : ℝ)).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t),
    Real.abs_exp] using
    (mul_le_mul_of_nonneg_right (cosh_pow_le_exp k ht.le)
      (Real.exp_pos (-x * Real.cosh t)).le).trans_eq (mul_comm _ _)

end GiantVortex.HyperbolicLaplace
end
