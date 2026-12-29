module

public import GiantVortex.CoreIntervalInterpolation
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Generic right-tail derivative decay by one-sided finite-interval interpolation.
No profile, ODE, or endpoint classification is assumed. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.Calculus

/-- A finite limit and an eventual bounded second derivative force the first
 derivative to vanish. The bound is only required on a right tail. -/
theorem tendsto_deriv_zero_of_tendsto_of_second_deriv_bounded
    (f : ℝ → ℝ) (ell B : ℝ) (hf : ContDiff ℝ 2 f)
    (hlimit : Tendsto f atTop (𝓝 ell)) (hB : 0 ≤ B)
    (hsecond : ∀ᶠ x in atTop, |deriv (deriv f) x| ≤ B) :
    Tendsto (deriv f) atTop (𝓝 0) := by
  have hfshift : ContDiff ℝ 2 (fun t => f t - ell) := hf.sub contDiff_const
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hden : 0 < 4 * (B + 1) := mul_pos (by norm_num) (by linarith only [hB])
  let δ : ℝ := ε / (4 * (B + 1))
  have hδ : 0 < δ := div_pos hε hden
  let S : ℝ := ε * δ / 8
  have hS : 0 < S := div_pos (mul_pos hε hδ) (by norm_num)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hsecond.and ((Metric.tendsto_nhds.mp hlimit) S hS))
  filter_upwards [eventually_ge_atTop A] with x hx
  have hvalues : ∀ t ∈ Icc x (x + δ), |f t - ell| ≤ S :=
    fun t ht => by simpa only [Real.dist_eq] using (hA t (hx.trans ht.1)).2.le
  have hcurves : ∀ t ∈ Icc x (x + δ), |deriv (deriv (fun s => f s - ell)) t| ≤ B :=
    fun t ht => by simpa only [deriv_sub_const_fun] using (hA t (hx.trans ht.1)).1
  have hinterp := RadialCore.abs_deriv_le_interval_interpolation
    (f := fun t => f t - ell) (a := x) (b := x + δ) (S := S) (T := B) (x := x)
    (lt_add_of_pos_right x hδ) hB
    (hfshift.differentiable (by norm_num)).differentiableOn
    (fun t _ => hfshift.differentiable_deriv_two t) hvalues hcurves
    ⟨le_rfl, le_add_of_nonneg_right hδ.le⟩
  have hderiv : |deriv f x| ≤ 2 * S / δ + B * δ := by
    simpa only [deriv_sub_const, add_sub_cancel_left] using hinterp
  have hscale : 4 * (B + 1) * δ = ε := mul_div_cancel₀ ε (ne_of_gt hden)
  have hvalue_term : 2 * S / δ = ε / 4 := by
    dsimp only [S]
    field_simp [ne_of_gt hδ]; ring
  have hcurve_term : B * δ ≤ ε / 4 := by nlinarith only [hscale, hδ.le]
  have hsmall : |deriv f x| < ε := by
    rw [hvalue_term] at hderiv
    linarith only [hderiv, hcurve_term, hε]
  simpa only [dist_zero_right, Real.norm_eq_abs] using hsmall

end GiantVortex.Calculus
end
