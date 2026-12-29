module

public import GiantVortex.RadialLangerCalculus
public import GiantVortex.RadialFiniteWeberProfiles
public import GiantVortex.RadialReflectionDerivatives
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual Langer solution and its inward-coordinate jets. -/

public section
open Set
namespace GiantVortex.RadialFiniteWeber

/-- The physical Langer transform remains C² after reflection. -/
theorem inward_langer_contDiffOn {f : ℝ → ℝ} (R : ℝ)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    ContDiffOn ℝ 2 (fun η => Real.sqrt (R - η) * f (R - η)) (Iio R) := by
  exact ((contDiffOn_id.sqrt (fun r hr => ne_of_gt hr)).mul hf).comp
    (contDiffOn_const.sub contDiffOn_id) (fun η hη => sub_pos.mpr hη)

/-- The first inward Langer jet, with the reflection sign explicit. -/
theorem inward_langer_deriv {f : ℝ → ℝ} {R η : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hη : η < R) :
    deriv (fun t => Real.sqrt (R - t) * f (R - t)) η =
      Real.sqrt (R - η) * deriv (fun t => f (R - t)) η -
        f (R - η) / (2 * Real.sqrt (R - η)) := by
  have hj := RadialCore.langer_hasDerivAt (sub_pos.mpr hη)
    (((hf.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds (sub_pos.mpr hη))).hasDerivAt)
  have hinward := hj.comp_const_sub R η
  calc
    _ = -(f (R - η) / (2 * Real.sqrt (R - η)) + Real.sqrt (R - η) * deriv f (R - η)) :=
      hinward.deriv
    _ = _ := by rw [deriv_comp_const_sub]; ring

/-- Reflection preserves the second derivative in the Langer equation. -/
theorem inward_langer_equation {f P : ℝ → ℝ} {R η : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hη : η < R)
    (hEq : deriv (deriv f) (R - η) + (R - η)⁻¹ * deriv f (R - η) =
      P (R - η) * f (R - η)) :
    deriv (deriv (fun t => Real.sqrt (R - t) * f (R - t))) η =
      (P (R - η) - 1 / (4 * (R - η) ^ 2)) *
        (Real.sqrt (R - η) * f (R - η)) := by
  exact (RadialTranslationCalculus.deriv_deriv_reflect (fun r => Real.sqrt r * f r) R η).trans
    (RadialCore.langer_equation hf (sub_pos.mpr hη) hEq)

end GiantVortex.RadialFiniteWeber
end
