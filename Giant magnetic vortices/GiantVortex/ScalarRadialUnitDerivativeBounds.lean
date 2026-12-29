module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Forward unit-interval derivative bounds for the scalar radial drift equation.
The integrating factor is the positive radial variable itself. -/

public section
open Set
namespace GiantVortex.ScalarRadial

/-- Bounds for both derivatives from value and forcing bounds on a forward unit interval. -/
theorem unit_derivative_bounds {f F : ℝ → ℝ} {u A B : ℝ}
    (hu : 1 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hODE : ∀ s ∈ Icc u (u + 1),
      deriv (deriv f) s + s⁻¹ * deriv f s = F s)
    (hfbound : ∀ s ∈ Icc u (u + 1), |f s| ≤ A)
    (hFbound : ∀ s ∈ Icc u (u + 1), |F s| ≤ B) :
    |deriv f u| ≤ 4 * A + 2 * B ∧
      |deriv (deriv f) u| ≤ 4 * A + 3 * B := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hsub : Icc u (u + 1) ⊆ Ioi (0 : ℝ) := fun s hs => hu0.trans_le hs.1
  have hfD : DifferentiableOn ℝ f (Icc u (u + 1)) :=
    (hf.differentiableOn (by norm_num)).mono hsub
  obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope f (by linarith : u < u + 1)
    hfD.continuousOn (hfD.mono Ioo_subset_Icc_self)
  have hzbound : |deriv f z| ≤ 2 * A := by
    rw [hslope, show u + 1 - u = 1 by ring, div_one]
    calc
      |f (u + 1) - f u| ≤ |f (u + 1)| + |f u| := abs_sub _ _
      _ ≤ A + A := add_le_add (hfbound (u + 1) ⟨by linarith, le_rfl⟩)
        (hfbound u ⟨le_rfl, by linarith⟩)
      _ = 2 * A := by ring
  let p : ℝ → ℝ := fun s => s * deriv f s
  have hdf : ContDiffOn ℝ 1 (deriv f) (Ioi 0) :=
    hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hpd : ∀ s ∈ Icc u (u + 1), HasDerivAt p (s * F s) s := by
    intro s hs
    have hd := (hdf.differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds (hsub hs))).hasDerivAt
    convert (hasDerivAt_id' s).fun_mul hd using 1
    rw [← hODE s hs]
    field_simp [(hsub hs).ne']
    ring
  have hflux : ∀ s ∈ Icc u (u + 1), ‖s * F s‖ ≤ (u + 1) * B := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hsub hs)]
    exact mul_le_mul hs.2 (hFbound s hs) (abs_nonneg _) (by linarith only [hu0])
  have hvar := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := z) (y := u)
    (fun s hs => (hpd s hs).hasDerivWithinAt) hflux (convex_Icc u (u + 1))
    ⟨hz.1.le, hz.2.le⟩ ⟨le_rfl, by linarith⟩
  have hdist : ‖u - z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hz.1.le)]
    linarith only [hz.2]
  have hvariation : |p u - p z| ≤ (u + 1) * B := by
    rw [← Real.norm_eq_abs]
    exact hvar.trans ((mul_le_mul_of_nonneg_left hdist
      (mul_nonneg (by linarith only [hu0]) hB)).trans_eq (mul_one _))
  have hpoint : |p z| ≤ (u + 1) * (2 * A) := by
    rw [show p z = z * deriv f z from rfl, abs_mul, abs_of_pos (hu0.trans hz.1)]
    exact mul_le_mul hz.2.le hzbound (abs_nonneg _) (by linarith only [hu0])
  have hweighted : u * |deriv f u| ≤ (u + 1) * (2 * A + B) := by
    calc
      u * |deriv f u| = |p u| := by
        rw [show p u = u * deriv f u from rfl, abs_mul, abs_of_pos hu0]
      _ ≤ |p u - p z| + |p z| := by
        simpa only [Real.norm_eq_abs, sub_add_cancel] using norm_add_le (p u - p z) (p z)
      _ ≤ (u + 1) * B + (u + 1) * (2 * A) := add_le_add hvariation hpoint
      _ = (u + 1) * (2 * A + B) := by ring
  have hfirst : |deriv f u| ≤ 4 * A + 2 * B := by
    apply (mul_le_mul_iff_right₀ hu0).mp
    calc
      u * |deriv f u| ≤ (u + 1) * (2 * A + B) := hweighted
      _ ≤ (2 * u) * (2 * A + B) := mul_le_mul_of_nonneg_right
        (by linarith only [hu]) (by linarith only [hA, hB])
      _ = u * (4 * A + 2 * B) := by ring
  have hinv1 : u⁻¹ ≤ 1 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hu0).mpr (by simpa only [one_mul] using hu)
  have hsecond : |deriv (deriv f) u| ≤ 4 * A + 3 * B := by
    calc
      |deriv (deriv f) u| = |F u - u⁻¹ * deriv f u| :=
        congrArg abs (eq_sub_of_add_eq (hODE u ⟨le_rfl, by linarith⟩))
      _ ≤ |F u| + |u⁻¹ * deriv f u| := abs_sub _ _
      _ = |F u| + u⁻¹ * |deriv f u| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hu0.le)]
      _ ≤ B + 1 * (4 * A + 2 * B) := add_le_add
        (hFbound u ⟨le_rfl, by linarith⟩)
        (mul_le_mul hinv1 hfirst (abs_nonneg _) zero_le_one)
      _ = 4 * A + 3 * B := by ring
  exact ⟨hfirst, hsecond⟩

end GiantVortex.ScalarRadial
end
