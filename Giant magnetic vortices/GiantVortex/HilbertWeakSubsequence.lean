module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Algebra.Module.Basic

/-! Weak subsequences in real Hilbert spaces, with no PDE assumptions. -/

noncomputable section
public section
open Set Filter Topology TopologicalSpace
namespace GiantVortex.HilbertCompactness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Sequential weak compactness in a separable real Hilbert space. -/
theorem exists_weak_subsequence_of_separable [SeparableSpace E]
    (u : ℕ → E) (M : ℝ) (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : E, ‖v‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L v)) := by
  have hc := WeakDual.isSeqCompact_closedBall ℝ E (0 : StrongDual ℝ E) M
  have hm : ∀ n, (InnerProductSpace.toDual ℝ E (u n)).toWeakDual ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) M := by
    intro n
    simpa only [mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
      dist_zero_right, LinearIsometryEquiv.norm_map] using hM n
  obtain ⟨f, hf, φ, hφ, hconv⟩ := hc hm
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f.toStrongDual,
    by simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map] using hf, φ, hφ, ?_⟩
  intro L
  obtain ⟨z, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective L
  have h := ((WeakDual.eval_continuous z).tendsto f).comp hconv
  convert h using 1
  · funext n
    exact (real_inner_comm z (u (φ n))).symm
  · congr 1
    exact (real_inner_comm z _).symm.trans (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ))

/-- Every bounded sequence in a real Hilbert space has a weakly convergent subsequence.
No separability assumption on the whole space is needed. -/
theorem exists_weak_subsequence (u : ℕ → E) (M : ℝ) (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : E, ‖v‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L v)) := by
  let S := (Submodule.span ℝ (range u)).topologicalClosure
  have : SeparableSpace S :=
    ((countable_range u).isSeparable.span (R := ℝ)).closure.separableSpace
  let v : ℕ → S := fun n => ⟨u n, Submodule.le_topologicalClosure _
    (Submodule.subset_span (mem_range_self n))⟩
  obtain ⟨w, hw, φ, hφ, hweak⟩ := exists_weak_subsequence_of_separable v M hM
  exact ⟨w.val, hw, φ, hφ, fun L => hweak (L.comp S.subtypeL)⟩

end GiantVortex.HilbertCompactness
end
