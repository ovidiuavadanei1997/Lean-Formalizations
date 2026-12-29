module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field

/-! Uniform scalar errors imply convergence along moving parameters and
escaping admissible degrees, without continuity of the approximating family. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.CompactDegreeUniformity

theorem tendsto_of_uniform_degree_error {X : Type*} [TopologicalSpace X]
    {N : ℕ} (F : X → Ici N → ℝ) (f : X → ℝ) (hf : Continuous f)
    (herror : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (x : X) (n : Ici N), M ≤ (n : ℕ) → |F x n - f x| < ε)
    (xs : ℕ → X) (x : X) (hxs : Tendsto xs atTop (𝓝 x))
    (ns : ℕ → Ici N) (hns : Tendsto (fun j => (ns j : ℕ)) atTop atTop) :
    Tendsto (fun j => F (xs j) (ns j)) atTop (𝓝 (f x)) := by
  have herr : Tendsto (fun j => F (xs j) (ns j) - f (xs j)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨M, hM⟩ := herror ε hε
    exact (hns.eventually (eventually_ge_atTop M)).mono
      (fun j hj => by simpa only [Real.dist_eq, sub_zero] using hM (xs j) (ns j) hj)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
    herr.add ((hf.tendsto x).comp hxs)

end GiantVortex.CompactDegreeUniformity
end
