module

public import GiantVortex.IntervalH2Compactness
public import GiantVortex.HilbertWeakSubsequence
public import Mathlib.MeasureTheory.Function.L2Space

/-! Hilbert structure and simultaneous weak-H² / strong-C¹ convergence. -/

noncomputable section
public section
open Set Filter Topology
namespace GiantVortex.IntervalH2Analysis
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- The usual weak-derivative norm makes the full H² graph a Hilbert space. -/
instance instInnerProductSpaceIntervalH2 : InnerProductSpace ℝ (IntervalH2 F a b) :=
  inferInstanceAs (InnerProductSpace ℝ (graphSubmodule F a b))

/-- Weak H² subsequence extraction, with the bound retained by the limit. -/
theorem exists_weak_subsequence (u : ℕ → IntervalH2 F a b) (M : ℝ) (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : IntervalH2 F a b, ‖v‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ L : IntervalH2 F a b →L[ℝ] ℝ, Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L v)) :=
  HilbertCompactness.exists_weak_subsequence u M hM

/-- A strong continuous representative limit agrees with the weak H² limit. -/
theorem representative_limit_eq (hab : a < b) (i : Fin 2) (u : ℕ → IntervalH2 F a b)
    (v : IntervalH2 F a b) (f : C(Icc a b, F))
    (hw : ∀ L : IntervalH2 F a b →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L v)))
    (hf : Tendsto (fun n => representative hab i (u n)) atTop (𝓝 f)) :
    f = representative hab i v := by
  exact ContinuousMap.ext fun x => ext_inner_left ℝ fun z =>
    tendsto_nhds_unique
      ((((innerSL ℝ z).comp (ContinuousMap.evalCLM ℝ x)).continuous.tendsto f).comp hf)
      (hw ((innerSL ℝ z).comp (traceCLM hab i x)))

/-- The same subsequence and the same H² element give weak H² convergence and strong C¹ convergence. -/
theorem exists_weak_h2_strong_c1_subsequence [ProperSpace F] (hab : a < b)
    (u : ℕ → IntervalH2 F a b) (M : ℝ) (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : IntervalH2 F a b, ‖v‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ L : IntervalH2 F a b →L[ℝ] ℝ,
        Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L v))) ∧
      Tendsto (fun n => representative hab 0 (u (φ n))) atTop (𝓝 (representative hab 0 v)) ∧
      Tendsto (fun n => representative hab 1 (u (φ n))) atTop (𝓝 (representative hab 1 v)) := by
  obtain ⟨v, hv, φ, hφ, hw⟩ := exists_weak_subsequence u M hM
  obtain ⟨f, g, ψ, hψ, hf, hg, _hd⟩ := exists_c1_subsequence hab (u ∘ φ) M (fun n => hM (φ n))
  have hw' (L : IntervalH2 F a b →L[ℝ] ℝ) :
      Tendsto (fun n => L (u ((φ ∘ ψ) n))) atTop (𝓝 (L v)) :=
    (hw L).comp hψ.tendsto_atTop
  exact ⟨v, hv, φ ∘ ψ, hφ.comp hψ, hw',
    (representative_limit_eq hab 0 (u ∘ φ ∘ ψ) v f hw' hf) ▸ hf,
    (representative_limit_eq hab 1 (u ∘ φ ∘ ψ) v g hw' hg) ▸ hg⟩

end GiantVortex.IntervalH2Analysis
end
