module

public import GiantVortex.ScalarRadialUnitDerivativeBounds
public import Mathlib.Analysis.Complex.Exponential

/-! Radial drift derivative estimates preserving an exponential envelope on a closed ray. -/

public section
open Set
namespace GiantVortex.ScalarRadial

/-- Forward intervals preserve the exponential rate and include the ray's left endpoint. -/
theorem exponential_derivative_bounds {f F : ℝ → ℝ} {a rate A B : ℝ}
    (ha : 1 ≤ a) (hrate : 0 ≤ rate) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hODE : ∀ s ∈ Ici a,
      deriv (deriv f) s + s⁻¹ * deriv f s = F s)
    (hfbound : ∀ s ∈ Ici a, |f s| ≤ A * Real.exp (-rate * (s - a)))
    (hFbound : ∀ s ∈ Ici a, |F s| ≤ B * Real.exp (-rate * (s - a))) :
    ∀ u ∈ Ici a,
      |deriv f u| ≤ (4 * A + 2 * B) * Real.exp (-rate * (u - a)) ∧
      |deriv (deriv f) u| ≤ (4 * A + 3 * B) * Real.exp (-rate * (u - a)) := by
  intro u hu
  have hsub : Icc u (u + 1) ⊆ Ici a := fun s hs => hu.trans hs.1
  have hexp : ∀ s ∈ Icc u (u + 1),
      Real.exp (-rate * (s - a)) ≤ Real.exp (-rate * (u - a)) := by
    intro s hs
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (sub_le_sub_right hs.1 a) (neg_nonpos.mpr hrate))
  have hunit := unit_derivative_bounds (ha.trans hu)
    (mul_nonneg hA (Real.exp_pos _).le) (mul_nonneg hB (Real.exp_pos _).le) hf
    (fun s hs => hODE s (hsub hs))
    (fun s hs => (hfbound s (hsub hs)).trans
      (mul_le_mul_of_nonneg_left (hexp s hs) hA))
    (fun s hs => (hFbound s (hsub hs)).trans
      (mul_le_mul_of_nonneg_left (hexp s hs) hB))
  simpa only [add_mul, mul_assoc] using hunit

end GiantVortex.ScalarRadial
end
