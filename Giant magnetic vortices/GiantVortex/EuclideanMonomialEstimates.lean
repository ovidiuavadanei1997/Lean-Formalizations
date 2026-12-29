module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pointwise quadratic and cubic differences with one unsquared difference factor. -/

public section
namespace GiantVortex.EuclideanMonomialEstimates
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem norm_coordinate_sub_le (z w : E) (i : Fin n) : ‖z i - w i‖ ≤ ‖z - w‖ :=
  PiLp.norm_apply_le (z - w) i

theorem norm_product_sub_le (z w : E) (i j : Fin n) :
    ‖z i * z j - w i * w j‖ ≤ (‖z‖ + ‖w‖) * ‖z - w‖ := by
  calc
    _ = ‖z i * (z j - w j) + (z i - w i) * w j‖ := by congr 1; ring
    _ ≤ ‖z i * (z j - w j)‖ + ‖(z i - w i) * w j‖ := norm_add_le _ _
    _ = ‖z i‖ * ‖z j - w j‖ + ‖z i - w i‖ * ‖w j‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖z‖ * ‖z - w‖ + ‖z - w‖ * ‖w‖ := add_le_add
      (mul_le_mul (PiLp.norm_apply_le z i) (norm_coordinate_sub_le z w j)
        (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_coordinate_sub_le z w i) (PiLp.norm_apply_le w j)
        (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem norm_triple_sub_le (z w : E) (i j k : Fin n) {T : ℝ}
    (hz : ‖z‖ ≤ T) (hw : ‖w‖ ≤ T) :
    ‖z i * z j * z k - w i * w j * w k‖ ≤
      (2 * T) * (‖z‖ + ‖w‖) * ‖z - w‖ := by
  have hT : 0 ≤ T := (norm_nonneg z).trans hz
  calc
    _ = ‖(z i * z j - w i * w j) * z k + w i * w j * (z k - w k)‖ := by
      congr 1; ring
    _ ≤ ‖(z i * z j - w i * w j) * z k‖ + ‖w i * w j * (z k - w k)‖ := norm_add_le _ _
    _ = ‖z i * z j - w i * w j‖ * ‖z k‖ + ‖w i‖ * ‖w j‖ * ‖z k - w k‖ := by
      rw [norm_mul, norm_mul, norm_mul]
    _ ≤ ((‖z‖ + ‖w‖) * ‖z - w‖) * T + (T * ‖w‖) * ‖z - w‖ := add_le_add
      (mul_le_mul (norm_product_sub_le z w i j) ((PiLp.norm_apply_le z k).trans hz)
        (norm_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul ((PiLp.norm_apply_le w i).trans hw) (PiLp.norm_apply_le w j)
        (norm_nonneg _) hT) (norm_coordinate_sub_le z w k) (norm_nonneg _) (by positivity))
    _ ≤ _ := by
      nlinarith only [mul_nonneg (mul_nonneg hT (norm_nonneg z)) (norm_nonneg (z - w))]

end GiantVortex.EuclideanMonomialEstimates
end
