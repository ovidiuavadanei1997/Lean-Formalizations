module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Actual almost-everywhere derivatives of the scalar reflected zero extension. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.IntervalCalculus

theorem ae_hasDerivAt_reflected_zero_extension {f d : ℝ → ℝ} {R : ℝ}
    (hd : ∀ x ∈ Ioi 0, HasDerivAt f (d x) x) :
    ∀ᵐ η, HasDerivAt (fun x => if x < R then f (R - x) else 0)
      (if η < R then -d (R - η) else 0) η := by
  filter_upwards [volume.ae_ne R] with η hη
  rcases lt_or_gt_of_ne hη with hlt | hgt
  · have he : (fun x => if x < R then f (R - x) else 0) =ᶠ[𝓝 η]
        (fun x => f (R - x)) :=
      (show ∀ᶠ x in 𝓝 η, x < R from Iio_mem_nhds hlt).mono
        (fun x hx => ite_eq_left hx)
    simpa only [ite_eq_left hlt, mul_neg_one] using
      ((hd (R - η) (sub_pos.mpr hlt)).comp η ((hasDerivAt_id η).const_sub R)).congr_of_eventuallyEq he
  · have he : (fun x => if x < R then f (R - x) else 0) =ᶠ[𝓝 η] (fun _ => (0 : ℝ)) :=
      (show ∀ᶠ x in 𝓝 η, R < x from Ioi_mem_nhds hgt).mono
        (fun x hx => ite_eq_right (not_lt_of_gt hx))
    simpa only [ite_eq_right (not_lt_of_gt hgt)] using
      (hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq he

end GiantVortex.IntervalCalculus
end
