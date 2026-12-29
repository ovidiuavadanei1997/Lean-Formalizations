module

public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Algebra.Module.Submodule.Pointwise

/-! Homogeneity of the exact distance to a linear subspace. -/

public section
open scoped Pointwise
namespace GiantVortex.ContinuousSubspaces
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive scaling preserves the subspace and scales its distance by the same factor. -/
theorem infDist_smul (S : Submodule ℝ E) (c : ℝ) (hc : 0 < c) (x : E) :
    Metric.infDist (c • x) (S : Set E) = c * Metric.infDist x (S : Set E) := by
  have hS : c • (S : Set E) = (S : Set E) := by
    rw [← Submodule.coe_pointwise_smul, Submodule.smul_eq_self_of_isUnit (isUnit_iff_ne_zero.mpr hc.ne')]
  simpa only [hS, Real.norm_eq_abs, abs_of_pos hc] using infDist_smul₀ hc.ne' (S : Set E) x

/-- The same homogeneity identity for the literal set range of a continuous linear map. -/
theorem infDist_range_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : F →L[ℝ] E) (c : ℝ) (hc : 0 < c) (x : E) :
    Metric.infDist (c • x) (Set.range T) = c * Metric.infDist x (Set.range T) :=
  infDist_smul T.range c hc x

end GiantVortex.ContinuousSubspaces
end
