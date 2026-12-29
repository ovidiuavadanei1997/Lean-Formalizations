module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar mean-value and integrating-factor steps on a fixed interval. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore

theorem exists_small_deriv_of_unit_range {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Icc a (a + 1)))
    (hd : DifferentiableOn ℝ f (Ioo a (a + 1)))
    (ha : 0 ≤ f a ∧ f a ≤ 1) (hb : 0 ≤ f (a + 1) ∧ f (a + 1) ≤ 1) :
    ∃ z ∈ Ioo a (a + 1), |deriv f z| ≤ 1 := by
  obtain ⟨z, hz, heq⟩ := exists_deriv_eq_slope f (by linarith : a < a + 1) hf hd
  refine ⟨z, hz, ?_⟩
  rw [heq, show a + 1 - a = 1 by ring, div_one, abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

theorem scalar_derivative_bound_from_point {p F : ℝ → ℝ} {R M H z : ℝ}
    (hM : 0 ≤ M) (hRM : 2 * (M + 1) ≤ R) (hH : 0 ≤ H)
    (hz : z ∈ Icc (-M - 1) (-M)) (hpz : |p z| ≤ 1)
    (hFc : ContinuousOn F (Icc (-M - 1) M))
    (hd : ∀ y ∈ Icc (-M - 1) M, HasDerivAt p (F y - (R + y)⁻¹ * p y) y)
    (hFb : ∀ y ∈ Icc (-M - 1) M, |F y| ≤ H) :
    ∀ y ∈ Icc (-M) M, |p y| ≤ 4 * (1 + (2 * M + 1) * H) := by
  have hR : 0 < R := by linarith only [hM, hRM]
  have hspan : ∀ s ∈ Icc (-M - 1) M, R / 2 ≤ R + s ∧ R + s ≤ 2 * R := by
    intro s hs
    constructor <;> linarith only [hM, hRM, hs.1, hs.2]
  have hpos : ∀ s ∈ Icc (-M - 1) M, 0 < R + s :=
    fun s hs => (half_pos hR).trans_le (hspan s hs).1
  have hdw : ∀ s ∈ Icc (-M - 1) M,
      HasDerivAt (fun t => (R + t) * p t) ((R + s) * F s) s := by
    intro s hs
    convert (((hasDerivAt_id' s).const_add R).fun_mul (hd s hs)) using 1
    field_simp [(hpos s hs).ne']; ring
  have hwc : ContinuousOn (fun s => (R + s) * F s) (Icc (-M - 1) M) :=
    (continuousOn_const.add continuousOn_id).mul hFc
  have hwb : ∀ s ∈ Icc (-M - 1) M, |(R + s) * F s| ≤ 2 * R * H := by
    intro s hs
    rw [abs_mul, abs_of_pos (hpos s hs)]
    exact mul_le_mul (hspan s hs).2 (hFb s hs) (abs_nonneg _) (by positivity)
  have hzfull : z ∈ Icc (-M - 1) M := ⟨hz.1, hz.2.trans (by linarith only [hM])⟩
  have hinit : |(R + z) * p z| ≤ 2 * R := by
    rw [abs_mul, abs_of_pos (hpos z hzfull)]
    simpa only [mul_one] using mul_le_mul (hspan z hzfull).2 hpz (abs_nonneg _) (by positivity)
  intro y hy
  have hzy : z ≤ y := hz.2.trans hy.1
  have hsub : Icc z y ⊆ Icc (-M - 1) M := Icc_subset_Icc hz.1 hy.2
  have hi : IntervalIntegrable (fun s => (R + s) * F s) volume z y :=
    (hwc.mono hsub).intervalIntegrable_of_Icc hzy
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hdw s (hsub (by simpa only [uIcc_of_le hzy] using hs))) hi
  have hInt : |∫ s in z..y, (R + s) * F s| ≤ (2 * R * H) * (2 * M + 1) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := z) (b := y) (f := fun s => (R + s) * F s) (C := 2 * R * H) (fun s hs => by
      rw [uIoc_of_le hzy] at hs
      simpa only [Real.norm_eq_abs] using hwb s (hsub ⟨hs.1.le, hs.2⟩))
    simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hzy)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hy.2, hz.1]) (by positivity))
  have hyfull : y ∈ Icc (-M - 1) M := ⟨by linarith only [hy.1], hy.2⟩
  have hweighted : (R + y) * |p y| ≤ 2 * R + (2 * R * H) * (2 * M + 1) := by
    have heq : (R + y) * p y = (R + z) * p z + ∫ s in z..y, (R + s) * F s := by linarith only [hFTC]
    calc
      (R + y) * |p y| = |(R + y) * p y| := by rw [abs_mul, abs_of_pos (hpos y hyfull)]
      _ ≤ |(R + z) * p z| + |∫ s in z..y, (R + s) * F s| := by rw [heq]; exact abs_add_le _ _
      _ ≤ 2 * R + (2 * R * H) * (2 * M + 1) := add_le_add hinit hInt
  apply (mul_le_mul_iff_right₀ (half_pos hR)).mp
  calc
    (R / 2) * |p y| ≤ (R + y) * |p y| :=
      mul_le_mul_of_nonneg_right (hspan y hyfull).1 (abs_nonneg (p y))
    _ ≤ 2 * R + (2 * R * H) * (2 * M + 1) := hweighted
    _ = (R / 2) * (4 * (1 + (2 * M + 1) * H)) := by ring

end GiantVortex.RadialCore
end
