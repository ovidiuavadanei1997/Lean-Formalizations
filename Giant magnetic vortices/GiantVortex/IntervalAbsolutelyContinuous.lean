module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Banach-valued absolutely continuous primitives

An interval-integrable Banach-valued function has an absolutely continuous
primitive. An absolutely continuous function with an integrable, almost-everywhere
specified derivative satisfies the fundamental theorem of calculus.
These results do not assert existence of representatives for weak derivatives.

Adapted from the generic Gallery waves analysis module `AbsolutelyContinuous`.
-/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
namespace GiantVortex.IntervalCalculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Integration gives absolute continuity for normed-space-valued functions. -/
theorem absolutelyContinuousOnInterval_integral {f : ℝ → F} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, f t) a b := by
  have hnorm := hf.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  refine squeeze_zero' (Eventually.of_forall (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))) ?_ hnorm
  filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall (fun _ h => h))] with E hE
  refine Finset.sum_le_sum (fun i hi => ?_)
  have h₁ : IntervalIntegrable f volume c (E.2 i).1 := hf.mono_set' (by
    have hx := hE.1 i hi
    grind [uIoc, uIcc])
  have h₂ : IntervalIntegrable f volume c (E.2 i).2 := hf.mono_set' (by
    have hx := hE.1 i hi
    grind [uIoc, uIcc])
  simpa only [dist_eq_norm, intervalIntegral.integral_interval_sub_left h₁ h₂,
    intervalIntegral.integral_interval_sub_left h₁.norm h₂.norm, Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_abs_integral_norm (f := f) (a := (E.2 i).2) (b := (E.2 i).1))

/-- The fundamental theorem with a Banach-valued derivative specified almost everywhere. -/
theorem integral_eq_sub_of_absolutelyContinuous_ae_hasDerivAt {f g : ℝ → F} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt f (g x) x) :
    (∫ x in a..b, g x) = f b - f a := by
  have hG := absolutelyContinuousOnInterval_integral hg (c := a) (left_mem_uIcc)
  have hzero : ∀ᵐ x, x ∈ uIcc a b →
      HasDerivAt (fun x => f x - ∫ t in a..x, g t) 0 x := by
    filter_upwards [hd, hg.ae_hasDerivAt_integral] with x hdx hgx hx
    simpa only [Pi.sub_def, sub_self] using (hdx hx).sub (hgx hx a left_mem_uIcc)
  obtain ⟨C, hC⟩ := (hf.fun_sub hG).const_of_ae_hasDerivAt_zero hzero
  have h : f b - (∫ t in a..b, g t) = f a := by
    simpa only [intervalIntegral.integral_same, sub_zero] using
      (hC b right_mem_uIcc).trans (hC a left_mem_uIcc).symm
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm)

end GiantVortex.IntervalCalculus
end
