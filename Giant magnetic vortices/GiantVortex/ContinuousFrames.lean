module

public import GiantVortex.ContinuousSubspaceLimits
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Continuous finite frames, their full linear ranges, and passage to endpoint limits. -/

noncomputable section
@[expose] public section
open Set Filter Topology
namespace GiantVortex.ContinuousSubspaces
variable {ι E P : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All linear combinations of a finite family, with the usual finite-dimensional domain. -/
def frame (v : ι → E) : (ι → ℝ) →L[ℝ] E := (Fintype.linearCombination ℝ v).toContinuousLinearMap

@[simp] theorem frame_apply (v : ι → E) (z : ι → ℝ) : frame v z = ∑ i, z i • v i := rfl

/-- The entire range, without any restriction on coefficients. -/
theorem range_frame (v : ι → E) : range (frame v) = (Submodule.span ℝ (range v) : Set E) := by
  exact congrArg (fun S : Submodule ℝ E => (S : Set E)) (Fintype.range_linearCombination ℝ v)

/-- Independent columns give an injective frame map. -/
theorem injective_frame {v : ι → E} (hv : LinearIndependent ℝ v) : Function.Injective (frame v) :=
  linearIndependent_iff_injective_fintypeLinearCombination.mp hv

/-- Continuous columns produce a continuous operator-valued frame. -/
theorem continuous_frame [TopologicalSpace P] (v : P → ι → E) (hv : Continuous v) :
    Continuous (fun p => frame (v p)) := by
  apply continuous_clm_apply.mpr
  intro z
  simp only [frame_apply]
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv).const_smul (z i)

/-- Transporting the columns transports their full span, including every coefficient vector. -/
theorem range_frame_map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) (v : ι → E) :
    range (frame (fun i => L (v i))) = L '' (Submodule.span ℝ (range v) : Set E) := by
  have he : frame (fun i => L (v i)) = L.comp (frame v) := by
    ext z
    simp only [frame_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul]
  rw [he, ← range_frame v]
  exact range_comp L (frame v)

end GiantVortex.ContinuousSubspaces
end
