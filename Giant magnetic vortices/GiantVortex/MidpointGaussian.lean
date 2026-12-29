module

public import GiantVortex.Frozen.InterfaceSolutionV1
public import GiantVortex.CHMOGaussianBarrier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Gaussian scalar comparison from a one-sided linear gauge bound, before
the affine intercept has been recovered. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.Midpoint

theorem second_reflect (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun t => f (-t))) x = deriv (deriv f) (-x) := by
  rw [show deriv (fun t => f (-t)) = fun t => -deriv f (-t) from
    funext (deriv_comp_neg f)]
  rw [deriv.fun_neg, deriv_comp_neg, neg_neg]

theorem scalar_gaussian {β : Ioo (0 : ℝ) 4} {Φ Γ : ℝ → ℝ} {c Y : ℝ}
    (hc : 0 < c) (hΦ : ContDiff ℝ 2 Φ)
    (hode : ∀ x, deriv (deriv Φ) x =
      Γ x ^ 2 * Φ x + (β : ℝ) * Φ x * (Φ x ^ 2 - 1))
    (hΦrange : ∀ x, 0 < Φ x ∧ Φ x < 1)
    (hlower : ∀ x ≥ Y, c * x ≤ Γ (-x)) :
    ∀ x ≥ max Y (4 / c), Φ (-x) ≤
      Real.exp (-(c / 2) * (x ^ 2 - (max Y (4 / c)) ^ 2) / 2) := by
  let X := max Y (4 / c)
  have hX : 0 < X := lt_of_lt_of_le (by positivity : 0 < 4 / c) (le_max_right _ _)
  have hcurve (x : ℝ) (hx : X ≤ x) :
      (c / 2) ^ 2 * x ^ 2 * Φ (-x) ≤ deriv (deriv (fun t => Φ (-t))) x := by
    have hcx : 4 ≤ c * x := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp ((le_max_right Y _).trans hx)
    have hgl := hlower x ((le_max_left _ _).trans hx)
    have hsq := mul_nonneg (sub_nonneg.mpr hgl) (by linarith only [hcx, hgl] :
      0 ≤ Γ (-x) + c * x)
    have hlarge : 16 ≤ (c * x) ^ 2 := by nlinarith only [hcx]
    have hcoef : (c / 2) ^ 2 * x ^ 2 ≤ Γ (-x) ^ 2 - (β : ℝ) := by
      nlinarith only [hsq, hlarge, β.property.2]
    have hmul := mul_le_mul_of_nonneg_right hcoef (hΦrange (-x)).1.le
    have hcubic := mul_nonneg (mul_nonneg β.property.1.le (hΦrange (-x)).1.le)
      (sq_nonneg (Φ (-x)))
    rw [second_reflect, hode]
    nlinarith only [hmul, hcubic]
  have hbound := CHMOBarrier.le_gaussian_of_bounded_nonneg_curvature
    (by positivity : 0 < c / 2) hX
    (show ContDiff ℝ 2 (fun t => Φ (-t)) from hΦ.comp contDiff_id.neg)
    (fun x _ => ⟨(hΦrange (-x)).1.le, (hΦrange (-x)).2.le⟩) hcurve
  intro x hx
  exact (hbound x hx).trans (mul_le_of_le_one_left (Real.exp_pos _).le (hΦrange (-X)).2.le)

end GiantVortex.Midpoint

end
