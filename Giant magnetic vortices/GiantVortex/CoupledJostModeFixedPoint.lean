module

public import GiantVortex.CoupledJostOperator
public import GiantVortex.LinearAffineFixedPoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Generic normalized affine points on one fixed closed-ray BCF space.
The unique point ranges over the whole space, not only a decay subclass.
No physical mode, cutoff compatibility or parameter continuity is defined. -/

public section

open Set
open scoped BoundedContinuousFunction

namespace GiantVortex.CoupledJostModeFixedPoint

/-- The literal constant normalized channel, on the entire typed ray. -/
@[expose] noncomputable def homogeneous (Y : ℝ) (j : Fin 2) :
    Ici Y →ᵇ (Fin 2 → ℝ) :=
  BoundedContinuousFunction.const (Ici Y) (Pi.single j 1)

/-- Complete point and channel characterization of the homogeneous term. -/
theorem homogeneous_apply (Y : ℝ) (j : Fin 2) (y : Ici Y) (i : Fin 2) :
    homogeneous Y j y i = if i = j then 1 else 0 := by
  classical
  by_cases h : i = j
  · subst i
    simp [homogeneous]
  · simp [homogeneous, h]

/-- Its norm bound is produced from the actual literal constant. -/
theorem norm_homogeneous_le (Y : ℝ) (j : Fin 2) :
    ‖homogeneous Y j‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro y
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rw [homogeneous_apply]
  split_ifs <;> norm_num

/-- Genuine unique affine point in the complete, unrestricted BCF space. -/
theorem existsUnique_normalized_fixedPoint {Y : ℝ}
    (d : CoupledJostOperator.Data Y) (j : Fin 2)
    (hL : ‖CoupledJostOperator.operator d‖ ≤ (1 / 2 : ℝ)) :
    ∃! F : Ici Y →ᵇ (Fin 2 → ℝ),
      F = homogeneous Y j + CoupledJostOperator.operator d F :=
  LinearAffineFixedPoint.existsUnique_affine_fixedPoint
    (CoupledJostOperator.operator d) (homogeneous Y j) hL

/-- The actual normalized fixed point has norm at most two. -/
theorem norm_fixedPoint_le_two {Y : ℝ}
    (d : CoupledJostOperator.Data Y) (j : Fin 2)
    (hL : ‖CoupledJostOperator.operator d‖ ≤ (1 / 2 : ℝ))
    (F : Ici Y →ᵇ (Fin 2 → ℝ))
    (hF : F = homogeneous Y j + CoupledJostOperator.operator d F) :
    ‖F‖ ≤ 2 :=
  (LinearAffineFixedPoint.norm_affine_fixedPoint_le
    (CoupledJostOperator.operator d) (homogeneous Y j) F hL hF).trans
      (by linarith [norm_homogeneous_le Y j])

/-- Joint witness with uniqueness against every actual BCF fixed point. -/
theorem exists_normalized_fixedPoint {Y : ℝ}
    (d : CoupledJostOperator.Data Y) (j : Fin 2)
    (hL : ‖CoupledJostOperator.operator d‖ ≤ (1 / 2 : ℝ)) :
    ∃ F : Ici Y →ᵇ (Fin 2 → ℝ),
      F = homogeneous Y j + CoupledJostOperator.operator d F ∧
      (∀ G : Ici Y →ᵇ (Fin 2 → ℝ),
        G = homogeneous Y j + CoupledJostOperator.operator d G → G = F) ∧
      ‖F‖ ≤ 2 := by
  obtain ⟨F, hF, hUnique⟩ := existsUnique_normalized_fixedPoint d j hL
  exact ⟨F, hF, hUnique, norm_fixedPoint_le_two d j hL F hF⟩

end GiantVortex.CoupledJostModeFixedPoint

end
