module

public import GiantVortex.RadialAbsoluteValueVariation
public import GiantVortex.PositiveRayLocalAE
public import GiantVortex.PositiveRayContinuousLp
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-! The manuscript's cap by one, on the full local Sobolev class. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialCap

theorem cap_absolutelyContinuousOnInterval {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => min (f x) 1) a b := by
  simpa only [Function.comp_def, id_eq] using
    (LipschitzWith.min_const (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)) 1).comp_absolutelyContinuousOnInterval hf

theorem abs_cap_le (x : ℝ) : |min x 1| ≤ |x| := by
  by_cases h : x ≤ 1
  · simp only [min_eq_left h, le_refl]
  · exact (by simpa only [min_eq_right (le_of_not_ge h), abs_one,
      abs_of_pos (lt_of_lt_of_le zero_lt_one (le_of_not_ge h))] using le_of_not_ge h)

theorem abs_deriv_cap_le {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hc : DifferentiableAt ℝ (fun y => min (f y) 1) x) :
    |deriv (fun y => min (f y) 1) x| ≤ |deriv f x| := by
  by_cases h : f x = 1
  · have hm : IsLocalMax (fun y => min (f y) 1) x :=
      Eventually.of_forall fun y => by simpa only [h, min_self] using min_le_right (f y) 1
    simpa only [hm.hasDerivAt_eq_zero hc.hasDerivAt, abs_zero] using abs_nonneg (deriv f x)
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have he : (fun y => min (f y) 1) =ᶠ[𝓝 x] f :=
        (hf.continuousAt.eventually (Iio_mem_nhds hlt)).mono fun _ hy => min_eq_left hy.le
      exact (congrArg abs (Filter.EventuallyEq.deriv_eq he)).le
    · have he : (fun y => min (f y) 1) =ᶠ[𝓝 x] (fun _ => 1) :=
        (hf.continuousAt.eventually (Ioi_mem_nhds hgt)).mono fun _ hy => min_eq_right hy.le
      simpa only [(hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq he |>.deriv, abs_zero]
        using abs_nonneg (deriv f x)

theorem cap_deriv_le_ae_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x : ℝ, x ∈ Icc a b → |deriv (fun y => min (f y) 1) x| ≤ |deriv f x| := by
  filter_upwards [hf.ae_differentiableAt, (cap_absolutelyContinuousOnInterval hf).ae_differentiableAt]
    with x hx hc hm
  exact abs_deriv_cap_le (hx ((uIcc_of_le hab).symm ▸ hm)) (hc ((uIcc_of_le hab).symm ▸ hm))

theorem cap_deriv_memLp_two_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : MemLp (deriv f) 2 (volume.restrict (Icc a b))) :
    MemLp (deriv (fun y => min (f y) 1)) 2 (volume.restrict (Icc a b)) := by
  apply hd.of_le ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1
    (cap_absolutelyContinuousOnInterval hf).intervalIntegrable_deriv).aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Icc).2
  filter_upwards [cap_deriv_le_ae_Icc hab hf] with x hx hm
  simpa only [Real.norm_eq_abs] using hx hm

theorem cap_memLp_two_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    MemLp (fun y => min (f y) 1) 2 (volume.restrict (Icc a b)) :=
  RadialVariation.memLp_of_continuousOn_Icc 2
    ((uIcc_of_le hab) ▸ (cap_absolutelyContinuousOnInterval hf).continuousOn)

theorem cap_deriv_le_ae_positive {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), |deriv (fun y => min (f y) 1) x| ≤ |deriv f x| :=
  RadialVariation.ae_positive_of_ae_compact fun a b ha hab => cap_deriv_le_ae_Icc hab (hf a b ha hab)

theorem cap_sq_le (x : ℝ) : (min x 1) ^ 2 ≤ x ^ 2 := by
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (min x 1)) (abs_nonneg x)).mpr (abs_cap_le x)

theorem cap_potential_le (x : ℝ) : (1 - (min x 1) ^ 2) ^ 2 ≤ (1 - x ^ 2) ^ 2 := by
  by_cases hx : x ≤ 1
  · simp only [min_eq_left hx, le_refl]
  · simpa only [min_eq_right (le_of_not_ge hx), one_pow, sub_self, zero_pow (by decide : 2 ≠ 0)]
      using sq_nonneg (1 - x ^ 2)

end GiantVortex.RadialCap
end
