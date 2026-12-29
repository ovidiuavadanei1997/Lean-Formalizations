module

public import GiantVortex.RightControlTransfer
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-! Immediate consequences of the two lower bounds. The chart on the
open disk is a topological embedding and its derivative is injective
at every point. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

variable {T : ℝ × ℝ → ExteriorC2Space β K}

theorem parameter_antilipschitz (h : parameterControl T) :
    AntilipschitzWith ⟨controlConstant K,(controlConstant_pos K).le⟩
      (fun z : disk => traceMap T z) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro z w
  change dist z.val w.val ≤ controlConstant K * dist (traceMap T z.val) (traceMap T w.val)
  rw [dist_eq_norm,dist_eq_norm]
  exact (h.1 _ z.property _ w.property).1

theorem parameter_embedding (h : parameterControl T) (ht : ContDiffOn ℝ 2 (traceMap T) disk) :
    Topology.IsEmbedding (fun z : disk => traceMap T z) :=
  (parameter_antilipschitz h).isEmbedding
    (continuousOn_iff_continuous_domRestrict.mp ht.continuousOn)

theorem parameter_derivative_injective (h : parameterControl T) {z : ℝ × ℝ} (hz : z ∈ disk) :
    Function.Injective (fderiv ℝ (traceMap T) z) := by
  intro x y he
  have hn := (h.2 z hz (x-y)).1
  rw [map_sub,he,sub_self,norm_zero,mul_zero] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

end GiantVortex.RightTail
end
