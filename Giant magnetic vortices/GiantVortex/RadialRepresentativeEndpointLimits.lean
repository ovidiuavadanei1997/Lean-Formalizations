module

public import GiantVortex.RadialH1Primitive
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Real

/-! Endpoint limits of a designated raw profile pass to its continuous
positive-ray representative. The raw limit is an explicit premise. Local H1
alone is never asserted to give an endpoint limit or a pointwise raw value.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.RadialRegularityOrdinary

theorem continuous_representative_closed_bound_on_open
    {u v : ℝ → ℝ} {U S : Set ℝ}
    (huv : u =ᵐ[volume.restrict (Ioi 0)] v)
    (hv : ContinuousOn v (Ioi 0)) (hU : IsOpen U) (hUpos : U ⊆ Ioi 0)
    (hS : IsClosed S) (hu : ∀ x ∈ U, u x ∈ S) : ∀ x ∈ U, v x ∈ S := by
  apply GiantVortex.RadialH1Ordinary.continuousOn_mem_closed_of_ae
    hU (hv.mono hUpos) hS
  have heq : u =ᵐ[volume.restrict U] v :=
    ae_restrict_of_ae_restrict_of_subset hUpos huv
  filter_upwards [ae_restrict_mem hU.measurableSet, heq] with x hx hux
  rw [← hux]
  exact hu x hx

theorem raw_limit_at_zero_transfers_to_continuous_representative
    {u v : ℝ → ℝ} {L : ℝ}
    (huv : u =ᵐ[volume.restrict (Ioi 0)] v)
    (hv : ContinuousOn v (Ioi 0))
    (hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  apply Metric.tendsto_nhdsWithin_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hraw⟩ := Metric.tendsto_nhdsWithin_nhds.1 hu (ε / 2) (half_pos hε)
  let U : Set ℝ := Metric.ball 0 δ ∩ Ioi 0
  have hU : IsOpen U := Metric.isOpen_ball.inter isOpen_Ioi
  have hbound : ∀ x ∈ U, v x ∈ Metric.closedBall L (ε / 2) :=
    continuous_representative_closed_bound_on_open huv hv hU inter_subset_right
      Metric.isClosed_closedBall (fun x hx => (hraw hx.2 hx.1).le)
  refine ⟨δ, hδ, ?_⟩
  intro x hx hdist
  exact lt_of_le_of_lt (hbound x ⟨hdist, hx⟩) (half_lt_self hε)

theorem raw_limit_at_infinity_transfers_to_continuous_representative
    {u v : ℝ → ℝ} {L : ℝ}
    (huv : u =ᵐ[volume.restrict (Ioi 0)] v)
    (hv : ContinuousOn v (Ioi 0)) (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto v atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨N, hraw⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hu (ε / 2) (half_pos hε))
  have hpos : Ioi (max N 0) ⊆ Ioi (0 : ℝ) :=
    fun x hx => lt_of_le_of_lt (le_max_right N 0) hx
  have hbound : ∀ x ∈ Ioi (max N 0), v x ∈ Metric.closedBall L (ε / 2) :=
    continuous_representative_closed_bound_on_open huv hv isOpen_Ioi hpos
      Metric.isClosed_closedBall
      (fun x hx => (hraw x ((le_max_left N 0).trans hx.le)).le)
  filter_upwards [eventually_gt_atTop (max N 0)] with x hx
  exact lt_of_le_of_lt (hbound x hx) (half_lt_self hε)

end GiantVortex.RadialRegularityOrdinary

end
