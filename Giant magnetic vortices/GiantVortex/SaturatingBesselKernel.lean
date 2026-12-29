module

public import GiantVortex.ModifiedBesselKernelExpansion
public import GiantVortex.SaturatingBesselWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the translated Bessel and planar Green kernels on the exterior
triangle. Both rows use the saturating weight at the integration point. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

private theorem planar_rows_bound {ρ q t : ℝ} (hρ : 0 < ρ) (hq : ρ ≤ q)
    (hq4 : q ≤ 4) (ht : 0 ≤ t) :
    |Real.sinh t / q| + |Real.cosh t| ≤ 700 / ρ ^ 2 * Real.exp t := by
  have hp := hρ.trans_le hq
  have hr := hq.trans hq4
  have hC : 1 / ρ + 1 ≤ 700 / ρ ^ 2 := by
    field_simp
    nlinarith only [hr, mul_le_mul_of_nonneg_right hr hρ.le]
  have hc := HyperbolicLaplace.cosh_le_exp_nonneg ht
  rw [abs_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr ht) hp.le),
    abs_of_pos (Real.cosh_pos _)]
  calc
    _ ≤ Real.exp t / ρ + Real.exp t :=
      add_le_add ((div_le_div_of_nonneg_right ((Real.sinh_lt_cosh t).le.trans hc) hp.le).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le hρ hq)) hc
    _ = (1 / ρ + 1) * Real.exp t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

private theorem remove_radial_factor {a b c d L D E : ℝ}
    (hr : |a - L * c| + |b + L * d| ≤ D * E)
    (hp : |c| + |d| ≤ D) :
    |a - c| + |b + d| ≤ D * (|L - 1| + E) := by
  have h₀ : |a - c| ≤ |a - L * c| + |L - 1| * |c| := by
    rw [show a - c = (a - L * c) + (L - 1) * c by ring, ← abs_mul]
    exact abs_add_le _ _
  have h₁ : |b + d| ≤ |b + L * d| + |L - 1| * |d| := by
    rw [show b + d = (b + L * d) - (L - 1) * d by ring, ← abs_mul]
    exact abs_sub _ _
  linarith only [h₀, h₁, hr, mul_le_mul_of_nonneg_left hp (abs_nonneg (L - 1))]

/-- The two rows as used in the translated exterior Green response. The
first derivative acts at the evaluation radius, leaving the measure factor
and the Bessel modes at the integration point unchanged. -/
theorem saturating_green_rows {ρ : ℝ} (hρ : 0 < ρ) (K R y s q : ℝ) (ν : Fin 2)
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hy : K ≤ y) (hs : y ≤ s)
    (hq : ρ ≤ q) (hq4 : q ≤ 4) (hqR : 8 ≤ q * R) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-(q * z) * Real.cosh t)
    let g : ℝ → ℝ := fun z => I ν.val (q * z)
    |(R + s) * (f (R + y) * g (R + s) - g (R + y) * f (R + s)) -
        Real.sinh (q * (s - y)) / q| +
      |(R + s) * (deriv f (R + y) * g (R + s) - deriv g (R + y) * f (R + s)) +
        Real.cosh (q * (s - y))| ≤
      2800 / ρ ^ 2 * (1 + s - y) ^ 2 * Real.exp (q * (s - y)) *
        min ((1 + s - K) / (R + K)) 1 := by
  intro f g
  have hp := hρ.trans_le hq
  have hy0 := zero_lt_one.trans_le (hK.trans hy)
  have hu := add_pos (zero_lt_one.trans_le hR) hy0
  have huv := add_le_add_right hs R
  have hx := hqR.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy0.le) hp.le)
  have hr := normalized_kernel_leading_form hρ q (R + y) (R + s) ν hq hq4 hu huv hx
  dsimp only at hr
  rw [add_sub_add_left_eq_sub, mul_div_assoc, mul_assoc (700 / ρ ^ 2 * _)] at hr
  have hplan := planar_rows_bound hρ hq hq4 (mul_nonneg hp.le (sub_nonneg.mpr hs))
  refine (remove_radial_factor hr hplan).trans ?_
  refine (mul_le_mul_of_nonneg_left (saturating_weight_kernel_ratio K R y s hK hR hy hs)
    (by positivity : 0 ≤ 700 / ρ ^ 2 * Real.exp (q * (s - y)))).trans ?_
  exact le_of_eq (by ring)

/-- Actual differentiation of the difference of the radial and planar kernels,
including at the diagonal. -/
theorem hasDerivAt_green_kernel_difference (R y s q : ℝ) (ν : Fin 2)
    (hq : 0 < q) (hu : 0 < R + y) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-(q * z) * Real.cosh t)
    let g : ℝ → ℝ := fun z => I ν.val (q * z)
    let G : ℝ → ℝ := fun x => (R + s) * (f (R + x) * g (R + s) - g (R + x) * f (R + s))
    let H : ℝ → ℝ := fun x => Real.sinh (q * (s - x)) / q
    HasDerivAt (fun x => G x - H x)
      ((R + s) * (deriv f (R + y) * g (R + s) - deriv g (R + y) * f (R + s)) +
        Real.cosh (q * (s - y))) y := by
  intro f g G H
  have hf : DifferentiableAt ℝ f (R + y) :=
    ((HyperbolicLaplace.hasDerivAt_moment (mul_pos hq hu) ν.val).comp
      (R + y) ((hasDerivAt_id' (R + y)).const_mul q)).differentiableAt
  have hg : DifferentiableAt ℝ g (R + y) :=
    ((hasDerivAt_I ν.val (q * (R + y))).comp
      (R + y) ((hasDerivAt_id' (R + y)).const_mul q)).differentiableAt
  have hshift := (hasDerivAt_id' y).const_add R
  have hG : HasDerivAt G
      ((R + s) * (deriv f (R + y) * g (R + s) - deriv g (R + y) * f (R + s))) y := by
    simpa only [mul_one, Function.comp_def, Pi.sub_apply, G] using
      ((((hf.hasDerivAt.comp y hshift).mul_const (g (R + s))).sub
        ((hg.hasDerivAt.comp y hshift).mul_const (f (R + s)))).const_mul (R + s))
  have hH : HasDerivAt H (-Real.cosh (q * (s - y))) y := by
    have harg := ((hasDerivAt_id' y).const_sub s).const_mul q
    refine (((Real.hasDerivAt_sinh _).comp y harg).div_const q).congr_deriv ?_
    field_simp
  simpa only [sub_neg_eq_add] using hG.fun_sub hH

/-- Uniform saturating comparison of the literal kernels and their first
derivatives in the evaluation variable. -/
theorem saturating_green_kernel {ρ : ℝ} (hρ : 0 < ρ) (K R y s q : ℝ) (ν : Fin 2)
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hy : K ≤ y) (hs : y ≤ s)
    (hq : ρ ≤ q) (hq4 : q ≤ 4) (hqR : 8 ≤ q * R) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-(q * z) * Real.cosh t)
    let g : ℝ → ℝ := fun z => I ν.val (q * z)
    let G : ℝ → ℝ := fun x => (R + s) * (f (R + x) * g (R + s) - g (R + x) * f (R + s))
    let H : ℝ → ℝ := fun x => Real.sinh (q * (s - x)) / q
    |G y - H y| + |deriv (fun x => G x - H x) y| ≤
      2800 / ρ ^ 2 * (1 + s - y) ^ 2 * Real.exp (q * (s - y)) *
        min ((1 + s - K) / (R + K)) 1 := by
  intro f g G H
  have hu := add_pos (zero_lt_one.trans_le hR) (zero_lt_one.trans_le (hK.trans hy))
  rw [(hasDerivAt_green_kernel_difference R y s q ν (hρ.trans_le hq) hu).deriv]
  exact saturating_green_rows hρ K R y s q ν hK hR hy hs hq hq4 hqR

end GiantVortex.ModifiedBessel
end
