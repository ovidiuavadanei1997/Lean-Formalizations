module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! The subsequence criterion in the actual topology of uniform convergence
on a supplied set. No continuity or boundedness of the original functions is
needed for this purely topological implication. -/

public section
open Set Filter
open scoped Topology UniformConvergence
namespace GiantVortex.LocalStateLimit

theorem tendstoUniformlyOn_of_subseq
    {E X : Type*} [UniformSpace E] (F : ℕ → X → E) (f : X → E) (s : Set X)
    (hsub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ κ : ℕ → ℕ,
      TendstoUniformlyOn (fun j => F (ns (κ j))) f atTop s) :
    TendstoUniformlyOn F f atTop s := by
  let Fs : ℕ → (s →ᵤ E) := fun j => UniformFun.ofFun (fun x : s => F j x)
  let fs : s →ᵤ E := UniformFun.ofFun (fun x : s => f x)
  have hlim : Tendsto Fs atTop (𝓝 fs) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨κ,hκ⟩ := hsub ns hns
    refine ⟨κ,UniformFun.tendsto_iff_tendstoUniformly.mpr ?_⟩
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hκ
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (UniformFun.tendsto_iff_tendstoUniformly.mp hlim)

end GiantVortex.LocalStateLimit
end
