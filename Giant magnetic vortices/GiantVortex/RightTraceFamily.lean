module

public import GiantVortex.RightLocalTrace
import GiantVortex.RightImageGraph
import Mathlib.Tactic.NormNum

/-! Common geometric consequences for a planar or radial chart. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

theorem controlled_trace_family {a : ℝ × ℝ} {b : ℝ} {r : Option ℝ}
    {T : ℝ × ℝ → ExteriorC2Space β K} {M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hb : 0 < b) (ht : chartOn β K r a b T) (hc : parameterControl T)
    (hi : ‖M.symm.toContinuousLinearMap‖ ≤ 8/7)
    (ho : ∀ z ∈ disk, ‖scaledDerivative T z - M.toContinuousLinearMap‖ ≤ 1/4) :
    ContDiffOn ℝ 2 T disk ∧ ContDiffOn ℝ 2 (traceMap T) disk ∧
      (∀ z ∈ disk, ‖T z‖ ≤ b ∧ volterra r (a+z) (T z) (T z) ∧
        ∀ v, ‖v‖ ≤ b → volterra r (a+z) v v → v = T z) ∧
      (∀ z ∈ disk, ∀ w ∈ disk,
        Real.sqrt ((z.1-w.1)^2 + (z.2-w.2)^2) ≤
          2 * controlConstant K * Real.sqrt (∑ i, (traceMap T z i - traceMap T w i)^2)) ∧
      (∃ V : Set (ℝ × ℝ), IsOpen V ∧ ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ 2 g V ∧
        traceMap T '' disk = {x : Fin 4 → ℝ | (x 1,-x 0) ∈ V ∧ (x 2,x 3) = g (x 1,-x 0)}) ∧
      traceMap T '' disk = {x | ∃ z ∈ disk, ∃ v : ExteriorC2Space β K, ‖v‖ ≤ b ∧ volterra r (a+z) v v ∧
        Tendsto (fun y => fieldG v 0 y) atTop (𝓝 0) ∧
        Tendsto (fun y => fieldH v 0 y) atTop (𝓝 0) ∧ x = cauchyTrace v} := by
  refine ⟨ht.1,ht.2.1,?_,fun z hz w hw => (hc.1 z hz w hw).2,
    trace_graph ht.2.1 hi ho,local_trace_set hb ht⟩
  intro z hz
  obtain ⟨hv,he⟩ := ht.2.2 z hz
  exact ⟨hv.trans (half_le_self hb.le),he⟩

theorem pointwise_trace_comparison {R C : ℝ} {U T : ℝ × ℝ → ExteriorC2Space β K}
    (hc : compared R C U T) (z : ℝ × ℝ) (hz : z ∈ disk) :
    jetSum norm (fun x => traceMap U x - traceMap T x) z (1,0) (0,1) ≤ 6*C/R := by
  have hx : ‖((1,0) : ℝ × ℝ)‖ ≤ 1 := by norm_num [Prod.norm_def]
  have hy : ‖((0,1) : ℝ × ℝ)‖ ≤ 1 := by norm_num [Prod.norm_def]
  obtain ⟨hr,h₀,h₁,h₂⟩ := hc.2 z hz
  rw [mul_div_assoc]
  exact (jetSum_le hx hy h₀ h₁ h₂).trans (mul_le_mul_of_nonneg_left hr (by norm_num))

end GiantVortex.RightTail
end
