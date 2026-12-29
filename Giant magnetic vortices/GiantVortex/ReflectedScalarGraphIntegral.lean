module

public import GiantVortex.ReflectedTailMeasure
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum

/-! The two scalar graph components retain their square integral under zero-extended reflection. -/

public section
open Set MeasureTheory
namespace GiantVortex.IntervalCalculus

theorem scalar_graph_reflection (f f₂ : ℝ → ℝ) (R M : ℝ)
    (hf : MemLp (fun r => (1 + (R - r) ^ 2) * f r) 2 (volume.restrict (Ioc 0 (R - M))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioc 0 (R - M)))) :
    MemLp (fun η => (1 + η ^ 2) * (if η < R then f (R - η) else 0)) 2
      (volume.restrict (Ici M)) ∧
    MemLp (fun η => if η < R then f₂ (R - η) else 0) 2 (volume.restrict (Ici M)) ∧
    (∫ η in Ici M, ((1 + η ^ 2) * (if η < R then f (R - η) else 0)) ^ 2 +
      (if η < R then f₂ (R - η) else 0) ^ 2) =
      ∫ r in Ioc (0 : ℝ) (R - M), ((1 + (R - r) ^ 2) * f r) ^ 2 + f₂ r ^ 2 := by
  have hw : MemLp (fun η => (1 + η ^ 2) * (if η < R then f (R - η) else 0)) 2
      (volume.restrict (Ici M)) := by
    simpa only [sub_sub_cancel, mul_ite, mul_zero] using memLp_reflected_zero_extension_tail hf
  refine ⟨hw, memLp_reflected_zero_extension_tail hf₂, ?_⟩
  simpa only [sub_sub_cancel, mul_ite, mul_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
    ite_add_ite, add_zero] using
    integral_reflected_zero_extension_tail
      (fun r => ((1 + (R - r) ^ 2) * f r) ^ 2 + f₂ r ^ 2) R M

end GiantVortex.IntervalCalculus
end
