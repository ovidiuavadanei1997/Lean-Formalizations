module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! The quantitative monotonicity form of the mean-value theorem. -/

public section
open Set
namespace GiantVortex

theorem distance_le_of_derivative_lower {f : ℝ → ℝ} {m x y : ℝ}
    (hm : 0 < m) (hx : 0 < x) (hy : 0 < y)
    (hf : ContinuousOn f (Ioi 0)) (hd : DifferentiableOn ℝ f (Ioi 0))
    (hderiv : ∀ t ∈ Ioi 0, m ≤ deriv f t) (hzero : f y = 0) :
    |x - y| ≤ |f x| / m := by
  have hg := (convex_Ioi (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv hf
    (by simpa only [isOpen_Ioi.interior_eq] using hd)
    (by simpa only [isOpen_Ioi.interior_eq] using hderiv)
  apply (le_div_iff₀ hm).mpr
  rcases le_total x y with hxy | hyx
  · have hh := hg x hx y hy hxy
    rw [hzero, zero_sub] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    have hab := neg_abs_le (f x)
    nlinarith only [hh, hab]
  · have hh := hg y hy x hx hyx
    rw [hzero, sub_zero] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    have hab := le_abs_self (f x)
    nlinarith only [hh, hab]

end GiantVortex
end
