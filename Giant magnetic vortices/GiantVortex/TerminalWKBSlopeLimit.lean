module

public import GiantVortex.FiniteWeberSlopeConvergence
public import GiantVortex.FiniteWeberVolterraTruncation
public import GiantVortex.TerminalWKBRayTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The n-first, truncation-second limit for the actual differentiated
terminal Volterra integral. Both remote derivative tails are retained. -/

public section
open Set MeasureTheory Filter
open scoped Topology
open GiantVortex.FiniteWeberVolterra
namespace GiantVortex.TerminalWKB

theorem terminalSlope_tendsto_raySlope {ι : Type*} {l : Filter ι}
    {p E f : ι → ℝ → ℝ} {T : ι → ℝ} {q H v r : ℝ → ℝ} {L : ℝ}
    (hq : Continuous q) (hq0 : ∀ s, 0 < q s) (hH : Continuous H) (hv : Continuous v)
    (hi : IntegrableOn (fun s => |H s| / q s) (Ici L))
    (hbound₀ : ∀ s ∈ Ici L, |v s| ≤ 2)
    (hpconv : ∀ M, L ≤ M → TendstoUniformlyOn p q l (Icc L M))
    (hEconv : ∀ M, L ≤ M → TendstoUniformlyOn E H l (Icc L M))
    (hfconv : ∀ M, L ≤ M → TendstoUniformlyOn f v l (Icc L M))
    (hr : Tendsto r atTop (𝓝 0))
    (htail₀ : ∀ M, L ≤ M → (∫ s in Ici M, |H s| / q s) ≤ r M)
    (hdata : ∀ M, L ≤ M → ∀ᶠ i in l,
      M ≤ T i ∧ ContinuousOn (p i) (Icc L (T i)) ∧ ContinuousOn (E i) (Icc L (T i)) ∧
      ContinuousOn (f i) (Icc L (T i)) ∧ (∀ s ∈ Icc L (T i), 0 < p i s) ∧
      (∀ s ∈ Icc L (T i), |f i s| ≤ 2) ∧
      (∫ s in M..T i, |E i s| / p i s) ≤ r M) :
    Tendsto (fun i => terminalSlope (p i) (E i) (f i) L (T i) L) l (𝓝 (raySlope q H v L L)) := by
  let B := q L + 1
  have hB : 0 < B := lt_add_of_pos_right (q L) zero_lt_one |>.trans' (hq0 L)
  have hpB : ∀ᶠ i in l, p i L ≤ B :=
    ((hpconv L le_rfl).tendsto_at ⟨le_rfl, le_rfl⟩).eventually
      (eventually_le_nhds (lt_add_one (q L)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / (16 * B) := div_pos hε (mul_pos (by norm_num) hB)
  obtain ⟨M, hLM, hMr⟩ := ((eventually_ge_atTop L).and
    ((Metric.tendsto_nhds.mp hr) (ε / (16 * B)) hδ)).exists
  have hrsmall : r M < ε / (16 * B) := (le_abs_self _).trans_lt (by
    simpa only [Real.dist_eq, sub_zero] using hMr)
  have hrnonneg : 0 ≤ r M :=
    (integral_nonneg (fun s => div_nonneg (abs_nonneg _) (hq0 s).le)).trans (htail₀ M hLM)
  have hrem : r M * 2 * B < ε / 4 := by
    have hm := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hB)).mp hrsmall
    nlinarith only [hm, hε]
  have hlocal := terminalSlope_tendsto_of_uniformlyOn hLM (hpconv M hLM) (hEconv M hLM)
    (hfconv M hLM) hq.continuousOn hH.continuousOn hv.continuousOn (fun s _ => hq0 s)
    (by
      filter_upwards [hdata M hLM] with i hi
      let sub : Icc L M ⊆ Icc L (T i) := Icc_subset_Icc le_rfl hi.1
      exact ⟨hi.2.1.mono sub, hi.2.2.1.mono sub, hi.2.2.2.1.mono sub,
        fun s hs => hi.2.2.2.2.1 s (sub hs)⟩)
  have hhalf : 0 < ε / 2 := half_pos hε
  filter_upwards [hdata M hLM, hpB, (Metric.tendsto_nhds.mp hlocal) (ε / 2) hhalf]
    with i hdi hpiB hnear
  obtain ⟨hMT, hpi, hEi, hfi, hposi, hbi, hti⟩ := hdi
  have hpL : 0 < p i L := hposi L ⟨le_rfl, hLM.trans hMT⟩
  have hfinite : |terminalSlope (p i) (E i) (f i) L (T i) L -
      terminalSlope (p i) (E i) (f i) L M L| < ε / 4 := by
    have ht := abs_terminalSlope_sub_truncation_div_le hpi hEi hfi hposi
      ⟨le_rfl, hLM⟩ hMT (fun s hs => hbi s ⟨hLM.trans hs.1, hs.2⟩)
    have ht' := (div_le_iff₀ hpL).mp ht
    exact ht'.trans_lt ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hti zero_le_two) hpL.le).trans
      (mul_le_mul_of_nonneg_left hpiB (mul_nonneg hrnonneg zero_le_two)) |>.trans_lt hrem)
  have hlimiting : |terminalSlope q H v L M L - raySlope q H v L L| < ε / 4 := by
    rw [abs_sub_comm]
    have ht := abs_raySlope_sub_truncation_div_le hq hq0 hH hv hi hbound₀ ⟨le_rfl, hLM⟩
    have ht' := (div_le_iff₀ (hq0 L)).mp ht
    exact ht'.trans_lt ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (htail₀ M hLM) zero_le_two) (hq0 L).le).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg hrnonneg zero_le_two)) |>.trans_lt hrem)
  have htriangle := (abs_sub_le
    (terminalSlope (p i) (E i) (f i) L (T i) L) (terminalSlope (p i) (E i) (f i) L M L)
    (raySlope q H v L L)).trans (add_le_add le_rfl (abs_sub_le
      (terminalSlope (p i) (E i) (f i) L M L) (terminalSlope q H v L M L) (raySlope q H v L L)))
  rw [Real.dist_eq] at hnear ⊢
  linarith only [htriangle, hfinite, hlimiting, hnear]

end GiantVortex.TerminalWKB
end
