module

public import GiantVortex.WeberActualVolterraDerivative
public import GiantVortex.LeftlineRawScalarRecoveryV1
public import GiantVortex.LeftlineGreenCompanionPrivateV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equality of the actual scalar kernel and the literal nested response.
Both improper product moments and the outer integral have actual L1 before
any integral algebra. No signed convergence is used as a Fubini premise. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.LeftlineScalarNestedKernelIdentityV1

open WeberActualModelKernel LeftlineRawScalarRecoveryV1

/-- Positivity of the inverse-square density gives an oriented primitive
majorant on the whole admitted closed ray. -/
theorem inversePrimitive_difference_bound {c : ℝ} (D : C(Iic c, ℝ))
    (hD : ∀ x, 0 < D x) {t y : ℝ} (hty : t ≤ y) (hy : y ≤ c) :
    0 ≤ inversePrimitive D c y - inversePrimitive D c t ∧
      |inversePrimitive D c y - inversePrimitive D c t| ≤
        |inversePrimitive D c t| := by
  have hd : ∀ x ∈ Iic c, HasDerivWithinAt (inversePrimitive D c)
      ((clamp D x ^ 2)⁻¹) (Iic c) x := fun x _ =>
    (inversePrimitive_hasDerivAt D hD c x).hasDerivWithinAt
  have hp : ∀ x ∈ Iic c, (0 : ℝ) ≤ (clamp D x ^ 2)⁻¹ :=
    fun _ _ => inv_nonneg.mpr (sq_nonneg _)
  have hdiff : 0 ≤ inversePrimitive D c y - inversePrimitive D c t := by
    simpa only [zero_mul] using
      PrivateScalarRayLimits.lower_slope_Iic (inversePrimitive D c)
        (fun x => (clamp D x ^ 2)⁻¹) hd hp hty hy
  have hc : inversePrimitive D c c = 0 := by simp only [inversePrimitive, intervalIntegral.integral_same]
  have hyn : inversePrimitive D c y ≤ 0 := by
    have he := PrivateScalarRayLimits.lower_slope_Iic (inversePrimitive D c)
      (fun x => (clamp D x ^ 2)⁻¹) hd hp hy (le_refl c)
    rw [hc, zero_mul] at he
    linarith only [he]
  have htn : inversePrimitive D c t ≤ 0 := by linarith only [hdiff, hyn]
  refine ⟨hdiff, ?_⟩
  rw [abs_of_nonneg hdiff, abs_of_nonpos htn]
  linarith only [hyn]

/-- Actual primitive moments and outer L1 identify the single Volterra
kernel with the displayed nested scalar response, including the endpoint.
The primitive-product L1 is a separate Gaussian/kernel-bound obligation. -/
theorem scalar_kernel_eq_nested_integral {c : ℝ} (D : C(Iic c, ℝ))
    (hD : ∀ x, 0 < D x) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Iic c)) (hgc : ContinuousOn g (Iic c))
    (hPg : IntegrableOn (fun t => inversePrimitive D c t * g t) (Iic c))
    (hOuter : IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ *
      ∫ t : ℝ in Iic s, g t) (Iic c))
    {x : ℝ} (hx : x ≤ c) :
    IntegrableOn (fun t : ℝ => kernel D x t * (clamp D t ^ 2)⁻¹ * g t) (Iic x) ∧
    (∫ t : ℝ in Iic x, kernel D x t * (clamp D t ^ 2)⁻¹ * g t) =
      ∫ s : ℝ in Iic x, (clamp D s ^ 2)⁻¹ * ∫ t : ℝ in Iic s, g t := by
  let P : ℝ → ℝ := inversePrimitive D c
  let H : ℝ → ℝ := fun y => ∫ t : ℝ in Iic y, g t
  let B : ℝ → ℝ := fun y => ∫ t : ℝ in Iic y, P t * g t
  let A : ℝ → ℝ := fun y => ∫ t : ℝ in Iic y, (P y - P t) * g t
  let J : ℝ → ℝ := fun y => ∫ s : ℝ in Iic y, (clamp D s ^ 2)⁻¹ * H s
  have hAint (y : ℝ) (hy : y ≤ c) :
      IntegrableOn (fun t => (P y - P t) * g t) (Iic y) := by
    have h := ((hg.mono_set (Iic_subset_Iic.mpr hy)).const_mul (P y)).sub
      (hPg.mono_set (Iic_subset_Iic.mpr hy))
    apply h.congr
    exact ae_of_all _ (fun t => by dsimp only [P, Pi.sub_apply]; ring)
  have hfact (y : ℝ) (hy : y ≤ c) : A y = P y * H y - B y := by
    dsimp only [A, H, B]
    rw [← integral_const_mul, ← integral_sub
      ((hg.mono_set (Iic_subset_Iic.mpr hy)).const_mul (P y))
      (hPg.mono_set (Iic_subset_Iic.mpr hy))]
    apply setIntegral_congr_fun measurableSet_Iic
    intro t _
    ring
  have hh := cumulative_actual_jet_and_zero_limit hg hgc
  have hpc : ContinuousOn (fun t => P t * g t) (Iic c) :=
    (inversePrimitive_continuous D hD c).continuousOn.mul hgc
  have hb := cumulative_actual_jet_and_zero_limit hPg hpc
  have hhc : ContinuousOn H (Iic c) := fun y hy => (hh.1 y hy).continuousWithinAt
  have hj := cumulative_actual_jet_and_zero_limit hOuter
    ((inverseSquare_continuous D hD).continuousOn.mul hhc)
  have hdA : ∀ y ∈ Iic c, HasDerivWithinAt A
      ((clamp D y ^ 2)⁻¹ * H y) (Iic c) y := by
    intro y hy
    have hd := (((inversePrimitive_hasDerivAt D hD c y).hasDerivWithinAt
      (s := Iic c)).mul (hh.1 y hy)).sub (hb.1 y hy)
    have halg : (clamp D y ^ 2)⁻¹ * H y + P y * g y - P y * g y =
        (clamp D y ^ 2)⁻¹ * H y := by ring
    rw [halg] at hd
    apply hd.congr_of_mem ?_ hy
    intro z hz
    exact hfact z hz
  have hzeroA : Tendsto A atBot (𝓝 (0 : ℝ)) := by
    have htail := LeftlineMagneticGreenCompanion.cumulative_tendsto_zero hPg.abs
    have hbound : ∀ᶠ y : ℝ in atBot, ‖A y‖ ≤
        ∫ t : ℝ in Iic y, |P t * g t| := by
      filter_upwards [eventually_le_atBot c] with y hy
      apply norm_integral_le_of_norm_le
        ((hPg.mono_set (Iic_subset_Iic.mpr hy)).abs)
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (inversePrimitive_difference_bound D hD ht hy).2 (abs_nonneg _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound htail)
  let F : ℝ → ℝ := fun y => A y - J y
  have hdF : ∀ y ∈ Iic c, HasDerivWithinAt F 0 (Iic c) y := by
    intro y hy
    have hdJ : HasDerivWithinAt J ((clamp D y ^ 2)⁻¹ * H y) (Iic c) y := hj.1 y hy
    simpa only [F, sub_self] using (hdA y hy).fun_sub hdJ
  have heq : ∀ y ∈ Iic c, F y = F c := fun y hy =>
    PrivateScalarRayLimits.eq_of_hasDerivWithinAt_zero_Iic F hdF hy le_rfl
  have hlim : Tendsto F atBot (𝓝 (0 : ℝ)) := by
    simpa only [F, sub_zero] using hzeroA.sub hj.2
  have hconst : Tendsto F atBot (𝓝 (F c)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot c] with y hy
    exact (heq y hy).symm
  have hz : F c = 0 := tendsto_nhds_unique hconst hlim
  have hAJ : A x = J x := sub_eq_zero.mp ((heq x hx).trans hz)
  have hpoint (t : ℝ) (ht : t ≤ x) :
      kernel D x t * (clamp D t ^ 2)⁻¹ * g t = (P x - P t) * g t := by
    rw [kernel_eq_primitive_difference D hD c ht]
    dsimp only [P]
    have hn := pow_ne_zero 2 (clamp_pos D hD t).ne'
    calc
      _ = (clamp D t ^ 2 * (clamp D t ^ 2)⁻¹) *
          ((inversePrimitive D c x - inversePrimitive D c t) * g t) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]
  have hKint : IntegrableOn
      (fun t : ℝ => kernel D x t * (clamp D t ^ 2)⁻¹ * g t) (Iic x) := by
    apply (hAint x hx).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact (hpoint t ht).symm
  refine ⟨hKint, ?_⟩
  change (∫ t : ℝ in Iic x, kernel D x t * (clamp D t ^ 2)⁻¹ * g t) = J x
  calc
    _ = A x := setIntegral_congr_fun measurableSet_Iic (fun t ht => hpoint t ht)
    _ = J x := hAJ

end GiantVortex.LeftlineScalarNestedKernelIdentityV1

end
