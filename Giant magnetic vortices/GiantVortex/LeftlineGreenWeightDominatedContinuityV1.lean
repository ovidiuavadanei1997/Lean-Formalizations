module

public import GiantVortex.WeberActualModelKernel
public import GiantVortex.LeftlineGreenCompanionPrivateV1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fixed-ray actual moments and dominated continuity of literal magnetic
Green positions. The max kernel is continuous across its diagonal; no
continuity of an indicator velocity kernel is asserted or used. -/

public section

open Set MeasureTheory

namespace GiantVortex.LeftlineGreenWeightFamilyV1

open WeberActualModelKernel

private theorem max_green_bound {b y t v w : ℝ} (hy : y ≤ b) (hv : |v| ≤ w) :
    ‖max (y - t) 0 * v‖ ≤ (|b| + |t|) * |w| := by
  have hsub : y - t ≤ |b| + |t| := by
    linarith only [hy, le_abs_self b, neg_le_abs t]
  have hmax : max (y - t) 0 ≤ |b| + |t| :=
    max_le hsub (add_nonneg (abs_nonneg b) (abs_nonneg t))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (y - t) 0)]
  exact mul_le_mul hmax (hv.trans (le_abs_self w)) (abs_nonneg v)
    (add_nonneg (abs_nonneg b) (abs_nonneg t))

/-- A common actual envelope and its first moment produce actual moments
of every coefficient and the causal max-kernel representation on one fixed
ray. The fixed-ray majorant is integrable before the representation is used. -/
theorem envelope_moments_and_causal_integral {A : Type*} {b : ℝ}
    (h : A → C(Iic b, ℝ)) (w : ℝ → ℝ)
    (hw : IntegrableOn w (Iic b))
    (htw : IntegrableOn (fun t : ℝ => t * w t) (Iic b))
    (hbound : ∀ (a : A) (t : Iic b), |h a t| ≤ w t.val) :
    IntegrableOn (fun t : ℝ => (|b| + |t|) * |w t|) (Iic b) ∧
      ∀ a : A,
        IntegrableOn (clamp (h a)) (Iic b) ∧
        IntegrableOn (fun t : ℝ => t * clamp (h a) t) (Iic b) ∧
        ∀ y : Iic b,
          IntegrableOn (fun t : ℝ => max (y.val - t) 0 * clamp (h a) t) (Iic b) ∧
          (∫ t : ℝ in Iic b, max (y.val - t) 0 * clamp (h a) t) =
            ∫ t : ℝ in Iic y.val, (y.val - t) * clamp (h a) t := by
  have hmajor : IntegrableOn (fun t : ℝ => (|b| + |t|) * |w t|) (Iic b) := by
    have hraw : IntegrableOn (fun t : ℝ => |b| * |w t| + |t * w t|) (Iic b) :=
      (hw.abs.const_mul |b|).add htw.abs
    apply hraw.congr_fun ?_ measurableSet_Iic
    intro t ht
    change |b| * |w t| + |t * w t| = (|b| + |t|) * |w t|
    rw [abs_mul]
    ring
  refine ⟨hmajor, ?_⟩
  intro a
  have hh : IntegrableOn (clamp (h a)) (Iic b) := by
    apply hw.abs.mono' ((clamp_continuous (h a)).continuousOn.aestronglyMeasurable measurableSet_Iic)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_eq_abs, clamp_apply (h a) ht]
    exact (hbound a ⟨t, ht⟩).trans (le_abs_self _)
  have hth : IntegrableOn (fun t : ℝ => t * clamp (h a) t) (Iic b) := by
    apply htw.abs.mono'
      ((continuous_id.mul (clamp_continuous (h a))).continuousOn.aestronglyMeasurable measurableSet_Iic)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    change |t * clamp (h a) t| ≤ |t * w t|
    rw [abs_mul, clamp_apply (h a) ht, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((hbound a ⟨t, ht⟩).trans (le_abs_self _)) (abs_nonneg t)
  refine ⟨hh, hth, ?_⟩
  intro y
  have hKc : Continuous (fun t : ℝ => max (y.val - t) 0 * clamp (h a) t) :=
    ((continuous_const.sub continuous_id).max continuous_const).mul (clamp_continuous (h a))
  have hK : IntegrableOn (fun t : ℝ => max (y.val - t) 0 * clamp (h a) t) (Iic b) := by
    apply hmajor.mono' (hKc.continuousOn.aestronglyMeasurable measurableSet_Iic)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    apply max_green_bound y.property
    rw [clamp_apply (h a) ht]
    exact hbound a ⟨t, ht⟩
  refine ⟨hK, ?_⟩
  have heq : (fun t : ℝ => max (y.val - t) 0 * clamp (h a) t) =
      (Iic y.val).indicator (fun t : ℝ => (y.val - t) * clamp (h a) t) := by
    funext t
    by_cases ht : t ≤ y.val
    · rw [indicator_of_mem (s := Iic y.val) ht, max_eq_left (sub_nonneg.mpr ht)]
    · rw [indicator_of_notMem (s := Iic y.val) ht, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)), zero_mul]
  rw [heq, setIntegral_indicator measurableSet_Iic,
    inter_eq_right.mpr (Iic_subset_Iic.mpr y.property)]

/-- The literal position family is jointly continuous, including the closed
ray endpoint. Dominated convergence is applied to the continuous max kernel
over the fixed Iic b carrier, using actual integrability produced above. -/
theorem green_position_joint_continuous {A : Type*} [MetricSpace A] {b : ℝ}
    (h : A → C(Iic b, ℝ))
    (hjoint : Continuous (fun z : A × Iic b => h z.1 z.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Iic b))
    (htw : IntegrableOn (fun t : ℝ => t * w t) (Iic b))
    (hbound : ∀ (a : A) (t : Iic b), |h a t| ≤ w t.val) :
    Continuous (fun z : A × Iic b =>
      ∫ t : ℝ in Iic z.2.val, (z.2.val - t) * clamp (h z.1) t) := by
  have hprep := envelope_moments_and_causal_integral h w hw htw hbound
  have hclamp : Continuous (fun z : A × ℝ => clamp (h z.1) z.2) :=
    hjoint.comp (continuous_fst.prodMk ((continuous_snd.min continuous_const).subtype_mk _))
  let F : (A × Iic b) → ℝ → ℝ := fun z t =>
    max (z.2.val - t) 0 * clamp (h z.1) t
  have hDCT : Continuous (fun z : A × Iic b => ∫ t : ℝ in Iic b, F z t) := by
    apply continuous_of_dominated (bound := fun t : ℝ => (|b| + |t|) * |w t|)
    · intro z
      exact (((hprep.2 z.1).2.2 z.2).1).aestronglyMeasurable
    · intro z
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      apply max_green_bound z.2.property
      rw [clamp_apply (h z.1) ht]
      exact hbound z.1 ⟨t, ht⟩
    · exact hprep.1
    · exact Filter.Eventually.of_forall (fun t =>
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).max continuous_const).mul
          (hclamp.comp (continuous_fst.prodMk continuous_const)))
  apply hDCT.congr
  intro z
  exact ((hprep.2 z.1).2.2 z.2).2

end GiantVortex.LeftlineGreenWeightFamilyV1

end
