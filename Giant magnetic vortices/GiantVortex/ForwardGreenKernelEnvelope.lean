module

public import GiantVortex.RadialKernelEnvelope
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds on radial Green numerators from decaying and growing mode envelopes. -/

public section
namespace GiantVortex.RadialKernelEnvelope

/-- The two square-root mode factors give the radial square-root ratio exactly. -/
theorem mode_envelope_product {u s q D : ℝ} (hu : 0 < u) (hs : 0 < s) :
    s * (D * Real.exp (-q * u) / Real.sqrt u *
      (D * Real.exp (q * s) / Real.sqrt s)) =
      D ^ 2 * Real.sqrt (s / u) * Real.exp (q * (s - u)) := by
  rw [Real.sqrt_div hs.le]
  have he : Real.exp (q * (s - u)) = Real.exp (-q * u) * Real.exp (q * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have hsqrt := Real.sq_sqrt hs.le
  field_simp [(Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr hs).ne']
  nlinarith only [hsqrt]

/-- A decaying mode and a growing mode control their radial product. -/
theorem mode_product_bound {u s q D a b : ℝ} (hu : 0 < u) (hs : 0 < s)
    (hD : 0 ≤ D)
    (ha : |a| ≤ D * Real.exp (-q * u) / Real.sqrt u)
    (hb : |b| ≤ D * Real.exp (q * s) / Real.sqrt s) :
    |s * (a * b)| ≤ D ^ 2 * Real.sqrt (s / u) * Real.exp (q * (s - u)) := by
  have hprod := mul_le_mul ha hb (abs_nonneg b)
    (div_nonneg (mul_nonneg hD (Real.exp_pos _).le) (Real.sqrt_nonneg _))
  calc
    |s * (a * b)| = s * (|a| * |b|) := by rw [abs_mul, abs_mul, abs_of_pos hs]
    _ ≤ s * (D * Real.exp (-q * u) / Real.sqrt u *
        (D * Real.exp (q * s) / Real.sqrt s)) :=
      mul_le_mul_of_nonneg_left hprod hs.le
    _ = _ := mode_envelope_product hu hs

/-- Both products in the forward Green numerator obey the same growing envelope. -/
theorem forward_numerator_bound {u s q D kᵤ iᵤ kₛ iₛ : ℝ}
    (hu : 0 < u) (hus : u ≤ s) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hku : |kᵤ| ≤ D * Real.exp (-q * u) / Real.sqrt u)
    (hiu : |iᵤ| ≤ D * Real.exp (q * u) / Real.sqrt u)
    (hks : |kₛ| ≤ D * Real.exp (-q * s) / Real.sqrt s)
    (his : |iₛ| ≤ D * Real.exp (q * s) / Real.sqrt s) :
    |s * (kᵤ * iₛ - iᵤ * kₛ)| ≤
      2 * D ^ 2 * Real.sqrt (s / u) * Real.exp (q * (s - u)) := by
  have hs := hu.trans_le hus
  have hforward := mode_product_bound hu hs hD hku his
  have hreverse := mode_product_bound (q := -q) hu hs hD
    (by simpa only [neg_neg] using hiu) hks
  have hexp : Real.exp (-q * (s - u)) ≤ Real.exp (q * (s - u)) := by
    apply Real.exp_le_exp.mpr
    have hnonneg := mul_nonneg hq (sub_nonneg.mpr hus)
    linarith only [hnonneg]
  have hreverse' := hreverse.trans (mul_le_mul_of_nonneg_left hexp
    (mul_nonneg (sq_nonneg D) (Real.sqrt_nonneg _)))
  have htriangle : |s * (kᵤ * iₛ - iᵤ * kₛ)| ≤
      |s * (kᵤ * iₛ)| + |s * (iᵤ * kₛ)| := by
    rw [mul_sub]
    simpa only [sub_eq_add_neg, abs_neg] using
      (abs_add_le (s * (kᵤ * iₛ)) (-(s * (iᵤ * kₛ))))
  nlinarith only [htriangle, hforward, hreverse']

/-- On a radial domain above one, the numerator has an affine exponential envelope. -/
theorem forward_numerator_affine_bound {u s q D kᵤ iᵤ kₛ iₛ : ℝ}
    (hu : 1 ≤ u) (hus : u ≤ s) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hku : |kᵤ| ≤ D * Real.exp (-q * u) / Real.sqrt u)
    (hiu : |iᵤ| ≤ D * Real.exp (q * u) / Real.sqrt u)
    (hks : |kₛ| ≤ D * Real.exp (-q * s) / Real.sqrt s)
    (his : |iₛ| ≤ D * Real.exp (q * s) / Real.sqrt s) :
    |s * (kᵤ * iₛ - iᵤ * kₛ)| ≤
      (2 * D ^ 2) * (1 + s - u) * Real.exp (q * (s - u)) := by
  refine (forward_numerator_bound (lt_of_lt_of_le zero_lt_one hu)
    hus hq hD hku hiu hks his).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_ratio_le_affine hu hus)
      (mul_nonneg (by norm_num) (sq_nonneg D))) (Real.exp_pos _).le

/-- Differentiating the literal numerator gives the same envelope for its first row. -/
theorem forward_kernel_derivative_bound {u s q D : ℝ} {f g : ℝ → ℝ}
    (hu : 1 ≤ u) (hus : u ≤ s) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u)
    (hdf : |deriv f u| ≤ D * Real.exp (-q * u) / Real.sqrt u)
    (hdg : |deriv g u| ≤ D * Real.exp (q * u) / Real.sqrt u)
    (hfs : |f s| ≤ D * Real.exp (-q * s) / Real.sqrt s)
    (hgs : |g s| ≤ D * Real.exp (q * s) / Real.sqrt s) :
    |deriv (fun z => s * (f z * g s - g z * f s)) u| ≤
      (2 * D ^ 2) * (1 + s - u) * Real.exp (q * (s - u)) := by
  have hd : HasDerivAt (fun z => s * (f z * g s - g z * f s))
      (s * (deriv f u * g s - deriv g u * f s)) u :=
    ((hf.hasDerivAt.mul_const (g s)).sub
      (hg.hasDerivAt.mul_const (f s))).const_mul s
  rw [hd.deriv]
  exact forward_numerator_affine_bound hu hus hq hD hdf hdg hfs hgs

end GiantVortex.RadialKernelEnvelope
end
