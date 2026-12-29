module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The Neumann inverse and its quantitative bound for a derivative whose
operator norm is at most one third. -/

noncomputable section
public section
namespace GiantVortex.NonlinearLeft

theorem invertible_id_sub_of_norm_le_third {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1/3) :
    (ContinuousLinearMap.id ℝ E-A).IsInvertible ∧
      ‖(ContinuousLinearMap.id ℝ E-A).inverse‖ ≤ 3/2 := by
  obtain ⟨u,hu⟩ := isUnit_one_sub_of_norm_lt_one (lt_of_le_of_lt hA (by norm_num : (1/3:ℝ)<1))
  have hi : (ContinuousLinearMap.id ℝ E-A).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := ↑u⁻¹) ?_ ?_
    · change (1-A)*(↑u⁻¹ : E →L[ℝ] E) = 1
      rw [← hu]
      exact u.val_inv
    · change (↑u⁻¹ : E →L[ℝ] E)*(1-A) = 1
      rw [← hu]
      exact u.inv_val
  refine ⟨hi,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0:ℝ)≤3/2)
  intro y
  have he := hi.self_apply_inverse y
  change (ContinuousLinearMap.id ℝ E-A).inverse y-A ((ContinuousLinearMap.id ℝ E-A).inverse y) = y at he
  have hn := norm_le_insert (A ((ContinuousLinearMap.id ℝ E-A).inverse y))
    ((ContinuousLinearMap.id ℝ E-A).inverse y)
  rw [norm_sub_rev,he] at hn
  have hbound := (A.le_opNorm ((ContinuousLinearMap.id ℝ E-A).inverse y)).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  linarith only [hn,hbound]

end GiantVortex.NonlinearLeft
end
