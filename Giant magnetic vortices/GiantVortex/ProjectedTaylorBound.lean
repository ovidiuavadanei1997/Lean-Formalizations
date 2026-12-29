module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Ring

/-! A Taylor approximation gives a distance estimate to the projected tangent
set by using its explicit tangent vector as a comparison point. -/

public section
namespace GiantVortex

theorem projected_taylor_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (S : Set E) (z f0 f1 d : E) (a C ε : ℝ)
    (hε : 0 ≤ ε) (hline : a • d ∈ S)
    (happrox : ‖z-(f1-f0)‖ ≤ C)
    (hTaylor : ‖f1-f0-a • d‖ ≤ ε*|a|) (ha : |a| ≤ ‖T z‖) :
    Metric.infDist (T z) (T '' S) ≤ ‖T‖*C+(‖T‖*ε)*‖T z‖ := by
  have htotal : ‖z-a • d‖ ≤ C+ε*|a| :=
    (norm_sub_le_norm_sub_add_norm_sub z (f1-f0) (a • d)).trans
      (add_le_add happrox hTaylor)
  calc
    Metric.infDist (T z) (T '' S) ≤ dist (T z) (T (a • d)) :=
      Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem T hline)
    _ = ‖T (z-a • d)‖ := by rw [dist_eq_norm,map_sub]
    _ ≤ ‖T‖*‖z-a • d‖ := T.le_opNorm _
    _ ≤ ‖T‖*(C+ε*|a|) := mul_le_mul_of_nonneg_left htotal (norm_nonneg T)
    _ ≤ ‖T‖*(C+ε*‖T z‖) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hε)) (norm_nonneg T)
    _ = ‖T‖*C+(‖T‖*ε)*‖T z‖ := by ring

end GiantVortex
end
