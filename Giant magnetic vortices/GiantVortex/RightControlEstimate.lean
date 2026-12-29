module

public import GiantVortex.RightControlPlanar
public import GiantVortex.RightControlSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The segment argument works with any trace chart whose scaled
derivative stays close to the same planar center matrix. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

theorem absorb_segment {M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hi : ‖M.symm.toContinuousLinearMap‖ ≤ 8/7) {x y : ℝ × ℝ}
    (he : ‖y - M x‖ ≤ (1/4)*‖x‖) :
    ‖x‖ ≤ 2*‖M.symm.toContinuousLinearMap‖*‖y‖ := by
  let c := ‖M.symm.toContinuousLinearMap‖
  have hc : 0 ≤ c := norm_nonneg _
  have hx : ‖x‖ ≤ c*‖M x‖ :=
    (congrArg norm (M.symm_apply_apply x).symm).trans_le
      (M.symm.toContinuousLinearMap.le_opNorm _)
  have hy : ‖M x‖ - ‖y‖ ≤ (1/4)*‖x‖ :=
    (norm_sub_norm_le (M x) y).trans ((norm_sub_rev _ _).trans_le he)
  have hm := mul_le_mul_of_nonneg_left hy hc
  have hs : c * ‖x‖ ≤ (8/7) * ‖x‖ :=
    mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  change ‖x‖ ≤ 2*c*‖y‖
  linarith only [hx,hm,hs,norm_nonneg x]

@[expose] def controlConstant (K : Ioi (0:ℝ)) : ℝ := (16/7) * Real.exp (4*(K:ℝ))

theorem controlConstant_pos (K : Ioi (0:ℝ)) : 0 < controlConstant K := by
  unfold controlConstant
  positivity

theorem unscale_control {M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hi : ‖M.symm.toContinuousLinearMap‖ ≤ 8/7) {x : ℝ × ℝ} {y : Fin 4 → ℝ}
    (he : ‖scaledProjection β K y - M x‖ ≤ (1/4)*‖x‖) :
    ‖x‖ ≤ controlConstant K * ‖y‖ := by
  refine (absorb_segment hi he).trans ?_
  have h := mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ 2 by norm_num)
  exact (mul_le_mul h (scaledProjection_bound β K y) (norm_nonneg _) (by norm_num)).trans_eq
    (by unfold controlConstant; ring)

@[expose] def parameterControl (T : ℝ × ℝ → ExteriorC2Space β K) : Prop :=
  (∀ z ∈ disk, ∀ w ∈ disk,
    ‖z-w‖ ≤ controlConstant K * ‖traceMap T z - traceMap T w‖ ∧
    length2 (z-w) ≤ 2 * controlConstant K * length4 (traceMap T z - traceMap T w)) ∧
  ∀ z ∈ disk, ∀ h : ℝ × ℝ, ‖h‖ ≤ controlConstant K * ‖fderiv ℝ (traceMap T) z h‖ ∧
    length2 h ≤ 2 * controlConstant K * length4 (fderiv ℝ (traceMap T) z h)

theorem control_of_oscillation {T : ℝ × ℝ → ExteriorC2Space β K}
    {M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hi : ‖M.symm.toContinuousLinearMap‖ ≤ 8/7)
    (ht : ContDiffOn ℝ 2 (traceMap T) disk)
    (ho : ∀ z ∈ disk, ‖scaledDerivative T z - M.toContinuousLinearMap‖ ≤ 1/4) :
    parameterControl T := by
  let F := fun z => scaledProjection β K (traceMap T z)
  have hf : ContDiffOn ℝ 2 F disk := ht.continuousLinearMap_comp (scaledProjection β K)
  have hd (z : ℝ × ℝ) (hz : z ∈ disk) :
      ‖fderiv ℝ F z - M.toContinuousLinearMap‖ ≤ 1/4 := by
    unfold F
    rw [scaled_fderiv ht hz]
    exact ho z hz
  constructor
  · intro z hz w hw
    have he := segment_error (by norm_num) hf hd hz hw
    unfold F at he
    rw [← map_sub] at he
    have h := unscale_control hi he
    exact ⟨h,euclidean_control (controlConstant_pos K).le h⟩
  · intro z hz x
    have he : ‖scaledProjection β K (fderiv ℝ (traceMap T) z x) - M x‖ ≤ 1/4*‖x‖ :=
      (scaledDerivative T z - M.toContinuousLinearMap).le_of_opNorm_le (ho z hz) x
    have h := unscale_control hi he
    exact ⟨h,euclidean_control (controlConstant_pos K).le h⟩

end GiantVortex.RightTail
end
