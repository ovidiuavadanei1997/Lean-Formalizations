module

public import GiantVortex.LeftlineKernelComparisonV1
public import GiantVortex.LeftlineKernelRescalingV1
public import GiantVortex.PrivateWeberModelKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for the literal physical positive-profile kernel. Actual
finite inverse-square integrability, positive reference maps and exact
scaling are produced from the displayed value comparisons, rather than
assumed as integral identities or kernel estimates. -/

public section

open Set Real MeasureTheory

namespace GiantVortex.LeftlinePhysicalKernelUniformBoundV1

open WeberActualModelKernel

/-- A common physical cutoff supplies BOTH numerical hypotheses of the
canonical model-kernel estimate, before every k and larger cutoff. -/
theorem exists_common_physical_kernel_cutoff {klo : ℝ} (hklo : 0 < klo) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ k : ℝ, klo ≤ k → ∀ Y : ℝ, Y0 ≤ Y →
      0 < k ∧ 0 < Real.sqrt (2 * k) ∧ 1 ≤ Y ∧
        1 ≤ Real.sqrt (2 * k) * Y ∧
        2 * k ≤ (Real.sqrt (2 * k) * Y) ^ 2 := by
  let scalelo : ℝ := Real.sqrt (2 * klo)
  have hscalelo : 0 < scalelo := Real.sqrt_pos.mpr (mul_pos (by norm_num) hklo)
  let Y0 : ℝ := 1 + 1 / scalelo
  have hY0 : 1 ≤ Y0 := by
    have hi : 0 ≤ 1 / scalelo := div_nonneg zero_le_one hscalelo.le
    dsimp only [Y0]
    linarith only [hi]
  have hscaleloY0 : 1 ≤ scalelo * Y0 := by
    dsimp only [Y0]
    rw [mul_add, mul_one, mul_one_div_cancel hscalelo.ne']
    linarith only [hscalelo]
  refine ⟨Y0, hY0, ?_⟩
  intro k hk Y hY
  have hkpos := hklo.trans_le hk
  have hscale : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (mul_pos (by norm_num) hkpos)
  have hscalelow : scalelo ≤ Real.sqrt (2 * k) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk (by norm_num))
  have hYone : 1 ≤ Y := hY0.trans hY
  have hscaleY : 1 ≤ Real.sqrt (2 * k) * Y := hscaleloY0.trans
    (mul_le_mul hscalelow hY (zero_le_one.trans hY0) hscale.le)
  have hYsq : 1 ≤ Y ^ 2 := by
    simpa only [one_pow] using
      (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hYone)).2 hYone
  refine ⟨hkpos, hscale, hYone, hscaleY, ?_⟩
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hkpos.le)]
  nlinarith only [mul_le_mul_of_nonneg_left hYsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hkpos.le)]

/-- The physical Jacobian and scaled inverse-distance factor combine to
1/(k|t|), not to an amplitude factor. -/
theorem physical_scale_kernel_constant {k t : ℝ} (hk : 0 < k) (ht : t ≠ 0) :
    (Real.sqrt (2 * k))⁻¹ * (2 / |Real.sqrt (2 * k) * t|) =
      1 / (k * |t|) := by
  have hscale : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (mul_pos (by norm_num) hk)
  have hs : Real.sqrt (2 * k) ^ 2 = 2 * k :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hk.le)
  rw [abs_mul, abs_of_pos hscale]
  field_simp [hscale.ne', (abs_pos.mpr ht).ne', hk.ne']
  nlinarith only [hs]

/-- Literal physical comparison with amp*weight(k,lambda*y) produces actual
D positivity and finite inverse-square L1 before the physical kernel bound.
The reference maps and their scaling identity are constructed in the proof.
Both coordinates remain in the actual physical ray, including noncausal zero. -/
theorem physical_kernel_bound_of_model_comparison {k Y amp : ℝ}
    (hk : 0 < k) (hY : 1 ≤ Y) (hscaleY : 1 ≤ Real.sqrt (2 * k) * Y)
    (hamp : 0 < amp) (D : C(Iic (-Y), ℝ))
    (hD : ∀ z : Iic (-Y),
      (10 / 21 : ℝ) * (amp * PrivateWeberModelKernel.weight k (Real.sqrt (2 * k) * z.val)) ≤ D z ∧
      D z ≤ (12 / 7 : ℝ) * (amp * PrivateWeberModelKernel.weight k (Real.sqrt (2 * k) * z.val))) :
    (∀ z : Iic (-Y), 0 < D z) ∧
      (∀ t x : ℝ, IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹) (Icc t x)) ∧
      ∀ x t : ℝ, x ≤ -Y → t ≤ -Y →
        0 ≤ kernel D x t ∧ kernel D x t ≤ (324 / 25 : ℝ) / (k * |t|) := by
  let scale : ℝ := Real.sqrt (2 * k)
  let X : ℝ := scale * Y
  have hscale : 0 < scale := Real.sqrt_pos.mpr (mul_pos (by norm_num) hk)
  have hX : 1 ≤ X := hscaleY
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hEcont : ContinuousOn (PrivateWeberModelKernel.weight k) (Iic (-X)) := by
    intro s hs
    have hsX : s ≤ -X := hs
    exact (PrivateWeberModelKernel.weight_continuousAt k
      (by linarith only [hsX, hXpos] : s < 0)).continuousWithinAt
  let E : C(Iic (-X), ℝ) := ⟨fun z => PrivateWeberModelKernel.weight k z.val, hEcont.domRestrict⟩
  have hEpos : ∀ z : Iic (-X), 0 < E z := by
    intro z
    apply PrivateWeberModelKernel.weight_pos k
    have hz : z.val ≤ -X := z.property
    linarith only [hz, hXpos]
  let σ : Iic (-Y) → Iic (-X) := fun y =>
    ⟨scale * y.val, by
      change scale * y.val ≤ -(scale * Y)
      have hh := mul_le_mul_of_nonneg_left y.property hscale.le
      nlinarith only [hh]⟩
  have hσ : Continuous σ := (continuous_const.mul continuous_subtype_val).subtype_mk _
  let M : C(Iic (-Y), ℝ) := ⟨fun y => amp * E (σ y), continuous_const.mul (E.continuous.comp hσ)⟩
  have hScaling := LeftlineKernelRescalingV1.positive_scaling_preparation
    hscale hamp (show X ≤ scale * Y from le_rfl) E M hEpos (by intro y; rfl)
  have hDM : ∀ z : Iic (-Y), (10 / 21 : ℝ) * M z ≤ D z ∧ D z ≤ (12 / 7 : ℝ) * M z :=
    fun z => hD z
  have hPrepared := LeftlineKernelComparisonV1.positive_lower_comparison_preparation
    (by norm_num : (0 : ℝ) < 10 / 21) D M hScaling.1 (fun z => (hDM z).1)
  refine ⟨hPrepared.1, fun t x => (hPrepared.2.2 t x).1, ?_⟩
  intro x t hx ht
  have htneg : t < 0 := by linarith only [ht, hY]
  refine ⟨kernel_nonneg D x t, ?_⟩
  by_cases htx : t ≤ x
  · have hscaledx : scale * x ≤ -X := by
      have hh := mul_le_mul_of_nonneg_left hx hscale.le
      dsimp only [X]
      nlinarith only [hh]
    have hscaledtx := mul_le_mul_of_nonneg_left htx hscale.le
    have hscaledt : scale * t ≤ -X := hscaledtx.trans hscaledx
    have hEKernel : kernel E (scale * x) (scale * t) =
        PrivateWeberModelKernel.kernel k (scale * x) (scale * t) := by
      rw [kernel, clamp_apply E hscaledt]
      change PrivateWeberModelKernel.weight k (scale * t) ^ 2 *
          (∫ s : ℝ in Icc (scale * t) (scale * x), (clamp E s ^ 2)⁻¹) =
        PrivateWeberModelKernel.weight k (scale * t) ^ 2 *
          (∫ s : ℝ in Icc (scale * t) (scale * x), PrivateWeberModelKernel.inverseSquare k s)
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      change (clamp E s ^ 2)⁻¹ = PrivateWeberModelKernel.inverseSquare k s
      rw [clamp_apply E (hs.2.trans hscaledx)]
      rfl
    have hMKernel := LeftlineKernelRescalingV1.kernel_eq_of_positive_scaling
      hscale hamp (show X ≤ scale * Y from le_rfl) E M hEpos (by intro y; rfl) (t := t) hx
    have hComp := LeftlineKernelComparisonV1.kernel_le_of_two_sided_comparison
      (by norm_num : (0 : ℝ) < 10 / 21) (by norm_num : (0 : ℝ) ≤ 12 / 7)
      D M hScaling.1 hDM x t
    norm_num only [show ((12 / 7 : ℝ) / (10 / 21)) ^ 2 = (324 / 25 : ℝ) by norm_num] at hComp
    have hcut : 2 * k ≤ X ^ 2 := by
      have hYsq : 1 ≤ Y ^ 2 := by
        simpa only [one_pow] using (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hY)).2 hY
      dsimp only [X, scale]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hk.le)]
      nlinarith only [mul_le_mul_of_nonneg_left hYsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk.le)]
    have hModel := (PrivateWeberModelKernel.kernel_bounds hk hX hcut hscaledtx hscaledx).2
    calc
      kernel D x t ≤ (324 / 25 : ℝ) * kernel M x t := hComp
      _ = (324 / 25 : ℝ) * (scale⁻¹ * PrivateWeberModelKernel.kernel k (scale * x) (scale * t)) := by
        rw [hMKernel, hEKernel]
      _ ≤ (324 / 25 : ℝ) * (scale⁻¹ * (2 / |scale * t|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hModel (inv_nonneg.mpr hscale.le)) (by norm_num)
      _ = (324 / 25 : ℝ) / (k * |t|) := by
        rw [physical_scale_kernel_constant hk htneg.ne]
        ring
  · rw [kernel_eq_zero_of_lt D (lt_of_not_ge htx)]
    positivity

/-- One Y0 and positive C=(324/25)/klo control every actual comparable
physical kernel, for every frequency above klo and every larger ray. -/
theorem exists_uniform_physical_kernel_bound {klo : ℝ} (hklo : 0 < klo) :
    ∃ Y0 C : ℝ, 1 ≤ Y0 ∧ 0 < C ∧ ∀ k : ℝ, klo ≤ k →
      ∀ Y : ℝ, Y0 ≤ Y → ∀ amp : ℝ, 0 < amp → ∀ D : C(Iic (-Y), ℝ),
      (∀ z : Iic (-Y),
        (10 / 21 : ℝ) * (amp * PrivateWeberModelKernel.weight k (Real.sqrt (2 * k) * z.val)) ≤ D z ∧
        D z ≤ (12 / 7 : ℝ) * (amp * PrivateWeberModelKernel.weight k (Real.sqrt (2 * k) * z.val))) →
      (∀ z : Iic (-Y), 0 < D z) ∧
        (∀ t x : ℝ, IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹) (Icc t x)) ∧
        ∀ x t : ℝ, x ≤ -Y → t ≤ -Y →
          0 ≤ kernel D x t ∧ kernel D x t ≤ C / |t| ∧ C / |t| ≤ C := by
  obtain ⟨Y0, hY0, hCut⟩ := exists_common_physical_kernel_cutoff hklo
  let C : ℝ := (324 / 25 : ℝ) / klo
  have hC : 0 < C := div_pos (by norm_num) hklo
  refine ⟨Y0, C, hY0, hC, ?_⟩
  intro k hk Y hY amp hamp D hD
  obtain ⟨hkpos, _hscale, hYone, hscaleY, _hmodelCut⟩ := hCut k hk Y hY
  have hP := physical_kernel_bound_of_model_comparison hkpos hYone hscaleY hamp D hD
  refine ⟨hP.1, hP.2.1, ?_⟩
  intro x t hx ht
  have htneg : t < 0 := by linarith only [ht, hYone]
  have habspos : 0 < |t| := abs_pos.mpr htneg.ne
  have habsone : 1 ≤ |t| := by rw [abs_of_neg htneg]; linarith only [ht, hYone]
  have hfreq : (324 / 25 : ℝ) / k ≤ (324 / 25 : ℝ) / klo :=
    div_le_div_of_nonneg_left (by norm_num) hklo hk
  have htail : (324 / 25 : ℝ) / (k * |t|) ≤ C / |t| := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hfreq habspos.le
  refine ⟨(hP.2.2 x t hx ht).1, (hP.2.2 x t hx ht).2.trans htail, ?_⟩
  apply (div_le_iff₀ habspos).2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left habsone hC.le

end GiantVortex.LeftlinePhysicalKernelUniformBoundV1

end
