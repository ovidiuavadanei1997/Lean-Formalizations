module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A replacement inside a positive compact interval preserves the two end
limits and integrability. These elementary facts support admissible variations. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialVariation

theorem deriv_eq_of_eqOn_outside {f g : ℝ → ℝ} {a b x : ℝ}
    (hfg : EqOn f g (Ioi 0 \ Icc a b)) (hx : x ∈ Ioi 0 \ Icc a b) :
    deriv f x = deriv g x :=
  Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset ((isOpen_Ioi.sdiff isClosed_Icc).mem_nhds hx)
      (fun _ hy => hfg hy))

theorem eventuallyEq_at_zero_of_eqOn_outside {f g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hfg : EqOn f g (Ioi 0 \ Icc a b)) : f =ᶠ[𝓝[>] (0 : ℝ)] g := by
  filter_upwards [self_mem_nhdsWithin,
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds ha))] with x hx hxa
  exact hfg ⟨hx, fun hm => (not_le_of_gt hxa) hm.1⟩

theorem eventuallyEq_atTop_of_eqOn_outside {f g : ℝ → ℝ} {a b : ℝ}
    (hfg : EqOn f g (Ioi 0 \ Icc a b)) : f =ᶠ[atTop] g := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop b] with x hx hxb
  exact hfg ⟨hx, fun hm => (not_le_of_gt hxb) hm.2⟩

theorem integrableOn_of_eqOn_outside {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Icc a b))
    (hfg : EqOn f g (Ioi 0 \ Icc a b)) : IntegrableOn g (Ioi 0) := by
  exact (hg.union ((hf.mono_set sdiff_subset).congr_fun hfg
    (measurableSet_Ioi.diff measurableSet_Icc))).mono_set (fun x hx => by
      by_cases hm : x ∈ Icc a b
      · exact Or.inl hm
      · exact Or.inr ⟨hx, hm⟩)

end GiantVortex.RadialVariation
end
