module

public import GiantVortex.RadialAbsoluteValueVariation
public import GiantVortex.LocalH1Primitive
public import GiantVortex.PositiveRayLocalAE
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Local H¹ control for signed smooth perturbations and their absolute values. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialVariation

theorem perturb_deriv_eq_ae_Icc {f ψ : ℝ → ℝ} {a b : ℝ} (t : ℝ) (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hψ : ContDiff ℝ ∞ ψ) :
    deriv (fun x => f x + t * ψ x) =ᵐ[volume.restrict (Icc a b)]
      fun x => deriv f x + t * deriv ψ x := by
  apply (ae_restrict_iff' measurableSet_Icc).2
  filter_upwards [hf.ae_differentiableAt] with x hx hm
  exact ((hx ((uIcc_of_le hab).symm ▸ hm)).hasDerivAt.add
    (((hψ.differentiable (by simp)) x).hasDerivAt.const_mul t)).deriv

theorem perturb_local_h1 {f ψ : ℝ → ℝ} {a b : ℝ} (t : ℝ) (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hfLp : MemLp f 2 (volume.restrict (Icc a b)))
    (hdfLp : MemLp (deriv f) 2 (volume.restrict (Icc a b)))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    AbsolutelyContinuousOnInterval (fun x => f x + t * ψ x) a b ∧
      MemLp (fun x => f x + t * ψ x) 2 (volume.restrict (Icc a b)) ∧
      MemLp (deriv (fun x => f x + t * ψ x)) 2 (volume.restrict (Icc a b)) := by
  have hψLp : MemLp ψ 2 (volume.restrict (Icc a b)) :=
    (hψ.continuous.memLp_of_hasCompactSupport hc : MemLp ψ 2 volume).mono_measure
      Measure.restrict_le_self
  have hdψLp : MemLp (deriv ψ) 2 (volume.restrict (Icc a b)) :=
    ((hψ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv :
      MemLp (deriv ψ) 2 volume).mono_measure Measure.restrict_le_self
  exact ⟨hf.add (AbsolutelyContinuousOnInterval.const_mul t
    (RadialH1Ordinary.contDiff_absolutelyContinuous_interval hψ a b)),
    hfLp.add (hψLp.const_mul t),
    (memLp_congr_ae (perturb_deriv_eq_ae_Icc t hab hf hψ)).2
      (hdfLp.add (hdψLp.const_mul t))⟩

theorem perturb_deriv_eq_ae_positive {f ψ : ℝ → ℝ} (t : ℝ)
    (hf : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hψ : ContDiff ℝ ∞ ψ) :
    deriv (fun x => f x + t * ψ x) =ᵐ[volume.restrict (Ioi 0)]
      fun x => deriv f x + t * deriv ψ x :=
  ae_positive_of_ae_compact fun a b ha hab =>
    (ae_restrict_iff' measurableSet_Icc).1 (perturb_deriv_eq_ae_Icc t hab (hf a b ha hab) hψ)

theorem abs_perturb_local_h1 {f ψ : ℝ → ℝ} {a b : ℝ} (t : ℝ) (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hfLp : MemLp f 2 (volume.restrict (Icc a b)))
    (hdfLp : MemLp (deriv f) 2 (volume.restrict (Icc a b)))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    AbsolutelyContinuousOnInterval (fun x => |f x + t * ψ x|) a b ∧
      MemLp (fun x => |f x + t * ψ x|) 2 (volume.restrict (Icc a b)) ∧
      MemLp (deriv (fun x => |f x + t * ψ x|)) 2 (volume.restrict (Icc a b)) := by
  obtain ⟨hAC, hLp, hdLp⟩ := perturb_local_h1 t hab hf hfLp hdfLp hψ hc
  exact ⟨RadialFirstVariationOrdinary.abs_absolutelyContinuousOnInterval hAC,
    RadialFirstVariationOrdinary.abs_memLp_two_Icc hLp,
    RadialFirstVariationOrdinary.ac_abs_deriv_memLp_two_Icc hab hAC hdLp⟩

end GiantVortex.RadialVariation
end
