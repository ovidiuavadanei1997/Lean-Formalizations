module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import GiantVortex.HilbertWeakSubsequence
import GiantVortex.L2PairIntegral

/-! Weak extraction and lower semicontinuity of the square integral. -/

public section
open MeasureTheory Set Filter Topology
namespace GiantVortex.RadialDirect

private theorem weak_subsequence_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : ℕ → E) {L : ℝ} (hl : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 L)) :
    ∃ v : E, ‖v‖ ^ 2 ≤ L ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ z : E, Tendsto (fun n => inner ℝ z (u (σ n))) atTop (𝓝 (inner ℝ z v)) := by
  have hn : Tendsto (fun n => ‖u n‖) atTop (𝓝 (Real.sqrt L)) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hl.sqrt
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hn).bddAbove
  obtain ⟨v, _, σ, hσ, hv⟩ := HilbertCompactness.exists_weak_subsequence u M
    (fun n => hM (mem_range_self n))
  have hw (z : E) : Tendsto (fun n => inner ℝ z (u (σ n))) atTop (𝓝 (inner ℝ z v)) :=
    hv (innerSL ℝ z)
  refine ⟨v, ?_, σ, hσ, hw⟩
  have hlim : Tendsto (fun n => ‖v‖ ^ 2 - 2 * inner ℝ v (u (σ n)) + ‖u (σ n)‖ ^ 2)
      atTop (𝓝 (‖v‖ ^ 2 - 2 * inner ℝ v v + L)) :=
    (tendsto_const_nhds.sub ((hw v).const_mul 2)).add (hl.comp hσ.tendsto_atTop)
  have hle := ge_of_tendsto' hlim (b := 0) fun n => by
    rw [← norm_sub_sq_real]
    exact sq_nonneg _
  rw [real_inner_self_eq_norm_sq] at hle
  linarith only [hle]

private theorem inner_eq_integral_mul {μ : Measure ℝ} {h u : ℝ → ℝ}
    (hh : MemLp h 2 μ) (hu : MemLp u 2 μ) :
    inner ℝ (hh.toLp h) (hu.toLp u) = ∫ r, h r * u r ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp, hu.coeFn_toLp] with r hr hs
  rw [Real.inner_apply, hr, hs]

/-- A sequence with convergent square integrals has a weakly convergent subsequence.
The limit costs at most the limiting square integral. -/
theorem exists_weak_subsequence_integral_sq_le {μ : Measure ℝ} {u : ℕ → ℝ → ℝ} {L : ℝ}
    (hu : ∀ i, MemLp (u i) 2 μ)
    (hl : Tendsto (fun i => ∫ r, (u i r) ^ 2 ∂μ) atTop (𝓝 L)) :
    ∃ v : ℝ → ℝ, MemLp v 2 μ ∧ (∫ r, v r ^ 2 ∂μ) ≤ L ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ h : ℝ → ℝ, MemLp h 2 μ →
        Tendsto (fun i => ∫ r, h r * u (σ i) r ∂μ) atTop (𝓝 (∫ r, h r * v r ∂μ)) := by
  let U := fun i => (hu i).toLp (u i)
  have hlim : Tendsto (fun i => ‖U i‖ ^ 2) atTop (𝓝 L) := by
    apply hl.congr'
    filter_upwards with i
    exact ((congrArg (fun x : ℝ => x ^ 2) (Lp.norm_toLp (u i) (hu i))).trans
      (IntervalCalculus.eLpNorm_two_toReal_sq (hu i))).symm
  obtain ⟨v, hv, σ, hσ, hw⟩ := weak_subsequence_norm_sq_le U hlim
  refine ⟨v, Lp.memLp v, ?_, σ, hσ, ?_⟩
  · rw [Lp.norm_def, IntervalCalculus.eLpNorm_two_toReal_sq (Lp.memLp v)] at hv
    exact hv
  intro h hh
  have he := inner_eq_integral_mul hh (Lp.memLp v)
  rw [Lp.toLp_coeFn] at he
  rw [← he]
  exact (hw (hh.toLp h)).congr' (Eventually.of_forall fun i =>
    inner_eq_integral_mul hh (hu (σ i)))

end GiantVortex.RadialDirect
end
