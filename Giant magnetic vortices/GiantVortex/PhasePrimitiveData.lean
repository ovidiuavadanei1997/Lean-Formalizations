module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
import GiantVortex.MidpointGaussian
import GiantVortex.InterfaceReverseScaling
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-! Initial data at the normal end for the two integrations of Γ''. -/
public section
open Set Filter
open scoped Topology
namespace GiantVortex.Midpoint

theorem primitive_data (β : Ioo (0 : ℝ) 4) (m : ℝ) :
    let U := interfaceOrbit β
    let R := fun t => U.2 (t + m) + Real.sqrt (β : ℝ) * (t + m)
    let D := fun t => deriv U.2 (t + m) + Real.sqrt (β : ℝ)
    (∀ t, HasDerivAt R (D t) t) ∧
    (∀ t, HasDerivAt D (2 * U.2 (t + m) * U.1 (t + m) ^ 2) t) ∧
    Tendsto R atBot (𝓝 0) ∧ Tendsto D atBot (𝓝 0) := by
  intro U R D
  have hu : InterfaceSolution β U := ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hshift : Tendsto (fun t => t + m) atBot atBot :=
    tendsto_atBot_add_const_right atBot m tendsto_id
  have hd := hu.2.1.differentiable (by norm_num)
  refine ⟨?_, ?_, hu.2.2.2.2.2.1.comp hshift, ?_⟩
  · intro t
    have d := (hd (t+m)).hasDerivAt.fun_add
      ((hasDerivAt_id' (t+m)).const_mul (Real.sqrt (β : ℝ)))
    rw [mul_one] at d
    exact d.comp_add_const t m
  · intro t
    have d := (hu.2.1.differentiable_deriv_two (t+m)).hasDerivAt
    rw [hu.2.2.2.1 (t+m)] at d
    exact (d.comp_add_const t m).add_const _
  · let f := fun t => U.2 (-t)
    have hc : ContDiff ℝ 2 f := hu.2.1.comp contDiff_id.neg
    have ha : Tendsto (fun t => f t - (Real.sqrt (β : ℝ) * t + 0)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, f, add_zero, mul_neg, sub_eq_add_neg] using
        hu.2.2.2.2.2.1.comp tendsto_neg_atTop_atBot
    have hcurv : ∀ᶠ t : ℝ in atTop, 0 ≤ deriv (deriv f) t := by
      refine Eventually.of_forall fun t => ?_
      unfold f
      rw [second_reflect]
      exact ((interfaceOrbit_characterization β).2.1 (-t)).2.2.2.2.2.2.le
    have ht := tendsto_deriv_of_affine_of_eventually_nonneg_second f _ _ hc ha hcurv
    have hn : Tendsto (deriv U.2) atBot (𝓝 (-Real.sqrt (β : ℝ))) := by
      simpa only [Function.comp_def, f, deriv_comp_neg, neg_neg] using
        (ht.comp tendsto_neg_atBot_atTop).neg
    simpa only [D, Function.comp_def, neg_add_cancel] using
      (hn.comp hshift).add_const (Real.sqrt (β : ℝ))

end GiantVortex.Midpoint
end
