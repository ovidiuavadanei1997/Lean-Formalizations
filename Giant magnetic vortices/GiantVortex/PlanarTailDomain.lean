module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.AtTopBot.Field

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PlanarTailDomain

private theorem planar_kernel_tendsto_atTop (q : ℝ) (hq : 0 < q) (y : ℝ) :
    Tendsto (fun s : ℝ => Real.sinh (q * (s - y)) / q) atTop atTop := by
  have hlin : Tendsto (fun s : ℝ => s - y) atTop atTop := by
    convert tendsto_atTop_add_const_right atTop (-y) tendsto_id using 1
    funext s
    simp only [id_eq, sub_eq_add_neg]
  apply tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop y] with s hs
  have harg : 0 ≤ q * (s - y) := mul_nonneg hq.le (sub_nonneg.mpr hs)
  have hbound : q * (s - y) ≤ Real.sinh (q * (s - y)) :=
    Real.self_le_sinh_iff.mpr harg
  apply (le_div_iff₀ hq).mpr
  simpa only [mul_comm] using hbound

/-- The literal planar forward kernel is not absolutely integrable on
any of its infinite forward integration rays when q is positive. -/
theorem planar_kernel_not_integrableOn (q : ℝ) (hq : 0 < q) (y : ℝ) :
    ¬ IntegrableOn (fun s : ℝ => Real.sinh (q * (s - y)) / q) (Ici y) := by
  intro hint
  have hlim := planar_kernel_tendsto_atTop q hq y
  have hevent : ∀ᶠ s : ℝ in atTop, 1 ≤ Real.sinh (q * (s - y)) / q :=
    hlim.eventually (eventually_ge_atTop 1)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  have htail : IntegrableOn (fun s : ℝ => Real.sinh (q * (s - y)) / q)
      (Ici (max y T)) :=
    hint.mono_set (fun s hs => (le_max_left y T).trans hs)
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ici (max y T)) := by
    apply htail.integrable.mono aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    rw [norm_one, Real.norm_eq_abs]
    exact (hT s ((le_max_right y T).trans hs)).trans (le_abs_self _)
  simp [integrableOn_const_iff] at hone

theorem constant_one_fails_planar_domain (q : ℝ) (hq : 0 < q) (K : ℝ) :
    ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Ici K) ∧
      ¬ (∀ y : ℝ, K ≤ y →
        IntegrableOn (fun s : ℝ => (Real.sinh (q * (s - y)) / q) * (1 : ℝ))
          (Ici y)) := by
  refine ⟨continuous_const.continuousOn, ?_⟩
  intro hdomain
  apply planar_kernel_not_integrableOn q hq K
  simpa only [mul_one] using hdomain K le_rfl

end GiantVortex.PlanarTailDomain

end
