module

public import GiantVortex.WeberActualModelKernel

/-! Actual global limits restrict to the source's exact comap filter.
This is independent of any chosen mode or weighted membership. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.LeftlineGlobalLimitsTailRestrictionV1

/-- Exact global-coordinate equality transports a finite scalar trace and
BOTH independent magnetic traces onto the literal closed-ray carriers. -/
theorem actual_global_limits_restrict_to_tail
    {b A : ℝ} (ξ ψ ψp : C(Iic b, ℝ))
    (M : ℝ → ℝ) (U : (ℝ → ℝ) × (ℝ → ℝ))
    (hstate : ∀ y : Iic b,
      ξ y = U.1 y.val ∧ ψ y = U.2 y.val ∧ ψp y = deriv U.2 y.val)
    (hξ : Tendsto (fun y => U.1 y / M y) atBot (𝓝 A))
    (hψ : Tendsto U.2 atBot (𝓝 0))
    (hψp : Tendsto (deriv U.2) atBot (𝓝 0)) :
    Tendsto (fun y : Iic b => ξ y / M y.val)
      (comap (fun y : Iic b => y.val) atBot) (𝓝 A) ∧
      Tendsto ψ (comap (fun y : Iic b => y.val) atBot) (𝓝 0) ∧
      Tendsto ψp (comap (fun y : Iic b => y.val) atBot) (𝓝 0) := by
  have hv : Tendsto (fun y : Iic b => y.val)
      (comap (fun y : Iic b => y.val) atBot) atBot := map_comap_le
  refine ⟨?_, ?_, ?_⟩
  · exact (hξ.comp hv).congr (fun y => by change U.1 y.val / M y.val = ξ y / M y.val; rw [(hstate y).1])
  · exact (hψ.comp hv).congr (fun y => (hstate y).2.1.symm)
  · exact (hψp.comp hv).congr (fun y => (hstate y).2.2.symm)

end GiantVortex.LeftlineGlobalLimitsTailRestrictionV1

end
