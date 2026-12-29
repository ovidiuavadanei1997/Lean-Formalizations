module

public import GiantVortex.HalfLineWeightedJetBasic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Exact transfer between ray limits and ambient representatives. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.HalfLineC1

theorem tendsto_representative_iff {K : ℝ} {f : Ici K → ℝ} {u : ℝ → ℝ} {l : ℝ}
    (h : ∀ x : Ici K, u x = f x) :
    Tendsto u atTop (𝓝 l) ↔
      Tendsto f (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 l) := by
  have hmap : map (fun x : Ici K => (x:ℝ))
      (comap (fun x : Ici K => (x:ℝ)) atTop) = atTop :=
    map_comap_of_mem (by simpa only [Subtype.range_coe] using Ici_mem_atTop K)
  conv_lhs => rw [← hmap, tendsto_map'_iff]
  exact iff_of_eq (congrArg (fun g : Ici K → ℝ =>
    Tendsto g (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 l)) (funext h))

end GiantVortex.HalfLineC1
end
