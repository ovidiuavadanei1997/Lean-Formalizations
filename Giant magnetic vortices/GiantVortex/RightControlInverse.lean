module

public import GiantVortex.RightControlProjection
import GiantVortex.ContractiveLinearInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Quantitative inversion of the scaled derivative at the center.
We retain a factor of two in the maximum-norm bounds for the change
to Euclidean lengths. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

theorem close_to_identity_inverse (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hl : ‖L - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1/8) :
    ∃ M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), M.toContinuousLinearMap = L ∧
      ‖M.symm.toContinuousLinearMap‖ ≤ 8/7 := by
  let I := ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have he : ‖I-L‖ ≤ 1/8 := (norm_sub_rev _ _).trans_le hl
  have hi := (NonlinearLeft.invertible_id_sub_of_norm_le_third (I-L)
    (he.trans (by norm_num))).1
  change (I - (I - L)).IsInvertible at hi
  rw [sub_sub_cancel] at hi
  obtain ⟨M,hM⟩ := hi
  refine ⟨M,hM,ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_⟩
  intro y
  let x := M.symm y
  have hx : L x = y := by rw [← hM]; exact M.apply_symm_apply y
  have hr : ‖x - L x‖ ≤ 1/8 * ‖x‖ := (I-L).le_of_opNorm_le he x
  have hn := norm_le_insert (L x) x
  rw [norm_sub_rev,hx] at hn
  rw [hx] at hr
  change ‖x‖ ≤ 8/7 * ‖y‖
  linarith only [hn,hr]

theorem center_oscillation {F : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hf : ∀ z ∈ disk, ‖F z - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1/16)
    (z : ℝ × ℝ) (hz : z ∈ disk) : ‖F z - F 0‖ ≤ 1/8 := by
  let I := ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have h := norm_sub_le (F z - I) (F 0 - I)
  rw [sub_sub_sub_cancel_right] at h
  exact h.trans ((add_le_add (hf z hz) (hf 0 zero_mem_disk)).trans (by norm_num))

theorem uniform_inverse_frame {T : ℝ × ℝ → ExteriorC2Space β K}
    (ht : ∀ z ∈ disk, ‖scaledDerivative T z - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1/16) :
    ∃ M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), M.toContinuousLinearMap = scaledDerivative T 0 ∧
      ‖M.symm.toContinuousLinearMap‖ ≤ 8/7 ∧
      ∀ z ∈ disk, ‖scaledDerivative T z - M.toContinuousLinearMap‖ ≤ 1/8 := by
  obtain ⟨M,hM,hInv⟩ := close_to_identity_inverse _ ((ht 0 zero_mem_disk).trans (by norm_num))
  exact ⟨M,hM,hInv,by rw [hM]; exact center_oscillation ht⟩

end GiantVortex.RightTail
end
