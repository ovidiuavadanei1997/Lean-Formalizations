module

public import GiantVortex.CompactLinearLowerBound
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-! Limits of distances to subspaces with continuous injective finite-dimensional frames. -/

noncomputable section
public section
open Set Filter Topology Metric
namespace GiantVortex.ContinuousSubspaces
variable {P E F : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

/-- A finite-dimensional linear range has an actual point attaining the Euclidean distance. -/
theorem exists_preimage_infDist (T : E →L[ℝ] F) (x : F) :
    ∃ z : E, infDist x (range T) = dist x (T z) := by
  obtain ⟨y, hy, hdist⟩ := T.range.closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0, T.range.zero_mem⟩ x
  obtain ⟨z, rfl⟩ := hy
  exact ⟨z, hdist⟩

/-- Vanishing distance to continuous injective frames puts the limiting vector in the limiting range. -/
theorem mem_range_of_tendsto_infDist (T : P → E →L[ℝ] F) (hT : Continuous T)
    (hinj : ∀ p, Function.Injective (T p))
    {p : ℕ → P} {p₀ : P} {x : ℕ → F} {x₀ : F}
    (hp : Tendsto p atTop (𝓝 p₀)) (hx : Tendsto x atTop (𝓝 x₀))
    (hd : Tendsto (fun n => infDist (x n) (range (T (p n)))) atTop (𝓝 0)) :
    x₀ ∈ range (T p₀) := by
  choose z hz using fun n => exists_preimage_infDist (T (p n)) (x n)
  have hdist : Tendsto (fun n => ‖x n - T (p n) (z n)‖) atTop (𝓝 0) := by
    simpa only [hz, dist_eq_norm] using hd
  have hsub := tendsto_zero_iff_norm_tendsto_zero.mpr hdist
  have himg : Tendsto (fun n => T (p n) (z n)) atTop (𝓝 x₀) := by
    simpa only [sub_sub_cancel, sub_zero] using hx.sub hsub
  obtain ⟨c, hc, hbound⟩ := CompactLinearLowerBound.exists_pos_uniform_lower_bound T hT hinj
  obtain ⟨M, hM⟩ := (isBounded_range_of_tendsto _ himg).exists_norm_le
  have hzbound (n : ℕ) : ‖z n‖ ≤ M / c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using
      (hbound (p n) (z n)).trans (hM _ (mem_range_self n)))
  obtain ⟨w, _hw, φ, hφ, hzconv⟩ := (isCompact_closedBall (0 : E) (M / c)).tendsto_subseq
    (fun n => (mem_closedBall_zero_iff).mpr (hzbound n))
  have happ : Continuous (fun q : P × E => T q.1 q.2) :=
    (hT.comp continuous_fst).clm_apply continuous_snd
  have hout := (happ.tendsto (p₀, w)).comp ((hp.comp hφ.tendsto_atTop).prodMk_nhds hzconv)
  exact ⟨w, tendsto_nhds_unique hout (himg.comp hφ.tendsto_atTop)⟩

end GiantVortex.ContinuousSubspaces
end
