module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Local integrability of all four radial densities on positive compact intervals. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialVariation

theorem compact_energy_integrabilities {φ a : ℝ → ℝ} {A B : ℝ} (n β : ℝ)
    (hA : 0 < A) (hφ : ContinuousOn φ (Icc A B)) (ha : ContinuousOn a (Icc A B))
    (hdφ : MemLp (deriv φ) 2 (volume.restrict (Icc A B)))
    (hda : MemLp (deriv a) 2 (volume.restrict (Icc A B))) :
    IntegrableOn (fun r => n ^ 2 / (2 * r) * (deriv a r) ^ 2) (Icc A B) ∧
    IntegrableOn (fun r => r * (deriv φ r) ^ 2) (Icc A B) ∧
    IntegrableOn (fun r => n ^ 2 / r * (a r) ^ 2 * (φ r) ^ 2) (Icc A B) ∧
    IntegrableOn (fun r => β / 2 * r * (1 - (φ r) ^ 2) ^ 2) (Icc A B) := by
  have hnz : ∀ r ∈ Icc A B, r ≠ 0 := fun r hr => ne_of_gt (lt_of_lt_of_le hA hr.1)
  exact ⟨IntegrableOn.continuousOn_mul
    (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun r hr => mul_ne_zero (by norm_num) (hnz r hr))) hda.integrable_sq isCompact_Icc,
    IntegrableOn.continuousOn_mul continuousOn_id hdφ.integrable_sq isCompact_Icc,
    (((continuousOn_const.div continuousOn_id hnz).mul (ha.pow 2)).mul
      (hφ.pow 2)).integrableOn_Icc,
    ((continuousOn_const.mul continuousOn_id).mul
      ((continuousOn_const.sub (hφ.pow 2)).pow 2)).integrableOn_Icc⟩

end GiantVortex.RadialVariation
end
