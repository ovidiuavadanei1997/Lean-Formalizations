module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.Push

/-! Sequential compactness turns vanishing errors along arbitrary convergent
parameter and escaping degree sequences into one uniform degree threshold.
Every degree stays in the original admissible subtype. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.CompactDegreeUniformity

theorem exists_uniform_cutoff {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [FirstCountableTopology X] {N : ℕ}
    (E : X → Ici N → ℝ)
    (hseq : ∀ xs : ℕ → X, ∀ x, Tendsto xs atTop (𝓝 x) →
      ∀ ns : ℕ → Ici N, Tendsto (fun j => (ns j : ℕ)) atTop atTop →
      Tendsto (fun j => E (xs j) (ns j)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (x : X) (n : Ici N), M ≤ (n : ℕ) → E x n < ε := by
  classical
  intro ε hε
  by_contra h
  push Not at h
  choose xs ns hns hbad using h
  have hninf : Tendsto (fun j => (ns j : ℕ)) atTop atTop :=
    tendsto_atTop_mono hns tendsto_id
  obtain ⟨x, _hx, κ, hκ, hxs⟩ := isSeqCompact_univ (fun j => mem_univ (xs j))
  have ht := hseq (xs ∘ κ) x hxs (ns ∘ κ) (hninf.comp hκ.tendsto_atTop)
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hbad (κ j))) hj

end GiantVortex.CompactDegreeUniformity
end
