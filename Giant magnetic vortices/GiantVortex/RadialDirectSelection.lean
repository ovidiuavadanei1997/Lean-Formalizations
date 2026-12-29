module

public import GiantVortex.RadialDirectSequence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! Simultaneous selection of the two values at one and all four energies.
Keeping the four limits on the same subsequence preserves their sum. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialDirect

theorem select_energies {n : ℕ} {β B m : ℝ} {U : ℕ → (ℝ → ℝ) × (ℝ → ℝ)}
    (hβ : 0 < β) (hU : ∀ i, RadialAdmissible n β (U i))
    (hf : ∀ i, (U i).1 1 ≤ 1) (ha : ∀ i, ((U i).2 1 - 1)^2 ≤ 2 * B)
    (hu : ∀ i, radialEnergy n β (U i) ≤ B)
    (ht : Tendsto (fun i => radialEnergy n β (U i)) atTop (𝓝 m)) :
    ∃ σ : ℕ → ℕ, ∃ b d M D C P : ℝ, StrictMono σ ∧
      Tendsto (fun i => (U (σ i)).1 1) atTop (𝓝 b) ∧
      Tendsto (fun i => (U (σ i)).2 1) atTop (𝓝 d) ∧
      Tendsto (fun i => ∫ r in Ioi (0 : ℝ), (n : ℝ)^2 / (2 * r) *
        (deriv (U (σ i)).2 r)^2) atTop (𝓝 M) ∧
      Tendsto (fun i => ∫ r in Ioi (0 : ℝ), r * (deriv (U (σ i)).1 r)^2) atTop (𝓝 D) ∧
      Tendsto (fun i => ∫ r in Ioi (0 : ℝ), (n : ℝ)^2 / r * (U (σ i)).2 r^2 *
        (U (σ i)).1 r^2) atTop (𝓝 C) ∧
      Tendsto (fun i => ∫ r in Ioi (0 : ℝ), β / 2 * r *
        (1 - (U (σ i)).1 r^2)^2) atTop (𝓝 P) ∧ M + D + C + P = m := by
  let M := fun i => ∫ r in Ioi (0 : ℝ), (n : ℝ)^2 / (2 * r) * (deriv (U i).2 r)^2
  let D := fun i => ∫ r in Ioi (0 : ℝ), r * (deriv (U i).1 r)^2
  let C := fun i => ∫ r in Ioi (0 : ℝ), (n : ℝ)^2 / r * (U i).2 r^2 * (U i).1 r^2
  let P := fun i => ∫ r in Ioi (0 : ℝ), β / 2 * r * (1 - (U i).1 r^2)^2
  let z := fun i => ((U i).1 1, (U i).2 1, M i, D i, C i, P i)
  have he (i : ℕ) : radialEnergy n β (U i) = M i + D i + C i + P i :=
    (energy_parts hβ (hU i)).2.2.2.2
  have hb (i : ℕ) : z i ∈ Icc (0, 0, 0, 0, 0, 0) (1, 2+B, B, B, B, B) := by
    obtain ⟨hm, hd, hc, hp, _⟩ := energy_parts hβ (hU i)
    obtain ⟨hf0, ha0⟩ := (hU i).2.2.2.1 1 zero_lt_one
    have hsum : M i + D i + C i + P i ≤ B := (he i).symm.trans_le (hu i)
    have hma : (U i).2 1 ≤ 2+B := by nlinarith only [ha i, sq_nonneg ((U i).2 1 - 2)]
    change 0 ≤ M i at hm
    change 0 ≤ D i at hd
    change 0 ≤ C i at hc
    change 0 ≤ P i at hp
    exact ⟨⟨hf0, ha0, hm, hd, hc, hp⟩, ⟨hf i, hma, by linarith only [hsum, hd, hc, hp],
      by linarith only [hsum, hm, hc, hp], by linarith only [hsum, hm, hd, hp],
      by linarith only [hsum, hm, hd, hc]⟩⟩
  obtain ⟨⟨b, d, m₁, m₂, m₃, m₄⟩, _, σ, hσ, hz⟩ := isCompact_Icc.tendsto_subseq hb
  have hM : Tendsto (M ∘ σ) atTop (𝓝 m₁) := hz.snd_nhds.snd_nhds.fst_nhds
  have hD : Tendsto (D ∘ σ) atTop (𝓝 m₂) := hz.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have hC : Tendsto (C ∘ σ) atTop (𝓝 m₃) := hz.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have hP : Tendsto (P ∘ σ) atTop (𝓝 m₄) := hz.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  refine ⟨σ, b, d, m₁, m₂, m₃, m₄, hσ, hz.fst_nhds, hz.snd_nhds.fst_nhds, hM, hD, hC, hP, ?_⟩
  exact tendsto_nhds_unique (((hM.add hD).add hC).add hP)
    ((ht.comp hσ.tendsto_atTop).congr' (Eventually.of_forall fun i => he (σ i)))

end GiantVortex.RadialDirect
end
