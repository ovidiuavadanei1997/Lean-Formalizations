module

public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Algebra.Ring.Real

/-! Intrinsic endpoint limits and ambient representatives agree on the actual interval. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.SubtypeEndpointLimits

theorem tendsto_representative {α β : Type*} {s : Set α} {l : Filter α} {q : Filter β}
    (hs : s ∈ l) (f : s → β) (F : α → β) (hF : ∀ x : s, F x = f x)
    (hf : Tendsto f (comap (fun x : s => (x : α)) l) q) : Tendsto F l q := by
  have hr : range (fun x : s => (x : α)) ∈ l := by simpa only [Subtype.range_val] using hs
  have h := hf.congr' (Eventually.of_forall (fun x => (hF x).symm))
  have hm := tendsto_map'_iff.mpr h
  rwa [map_comap_of_mem hr] at hm

theorem reflected_endpoint_tendsto (R : ℝ) :
    Tendsto (fun u : ℝ => R - u) (𝓝[>] 0) (𝓝[<] R) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using ((tendsto_const_nhds (x := R)).sub hu)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact sub_lt_self R hu

theorem radial_endpoint_tendsto (K R : ℝ) :
    Tendsto (fun x : Ico K R => R - (x : ℝ))
      (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hv : Tendsto (fun x : Ico K R => (x : ℝ))
        (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 R) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    simpa only [sub_self] using ((tendsto_const_nhds (x := R)).sub hv)
  · exact Eventually.of_forall (fun x => sub_pos.mpr x.property.2)

end GiantVortex.SubtypeEndpointLimits
end
