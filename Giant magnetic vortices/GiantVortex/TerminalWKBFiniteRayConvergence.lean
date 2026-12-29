module

public import GiantVortex.TerminalWKBFiniteRayComparison
public import GiantVortex.FiniteWeberOperatorUniformContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The two-stage Volterra limit. First compare on a fixed truncation window;
then let its remote weighted defect mass tend to zero. All finite regularity,
positivity, equations and bounds are required only eventually at that window. -/

public section
open Set MeasureTheory Filter
open scoped Topology
open GiantVortex.FiniteWeberVolterra
namespace GiantVortex.TerminalWKB

theorem tendstoUniformlyOn_finite_corrections {ι : Type*} {l : Filter ι}
    {p E f : ι → ℝ → ℝ} {T : ι → ℝ} {q H v r : ℝ → ℝ} {L K : ℝ}
    (hq : Continuous q) (hq0 : ∀ s, 0 < q s) (hH : Continuous H) (hv : Continuous v)
    (hi : IntegrableOn (fun s => |H s| / q s) (Ici L))
    (hbound₀ : ∀ s ∈ Ici L, |v s| ≤ 2)
    (hfix₀ : ∀ x ∈ Ici L, v x = 1 + rayValue q H v L x)
    (hpconv : ∀ M, L ≤ M → TendstoUniformlyOn p q l (Icc L M))
    (hEconv : ∀ M, L ≤ M → TendstoUniformlyOn E H l (Icc L M))
    (hr : Tendsto r atTop (𝓝 0))
    (htail₀ : ∀ M, L ≤ M → (∫ s in Ici M, |H s| / q s) ≤ r M)
    (hdata : ∀ M, L ≤ M → ∀ᶠ i in l,
      M ≤ T i ∧ ContinuousOn (p i) (Icc L (T i)) ∧ ContinuousOn (E i) (Icc L (T i)) ∧
      ContinuousOn (f i) (Icc L (T i)) ∧ (∀ s ∈ Icc L (T i), 0 < p i s) ∧
      (∀ s ∈ Icc L (T i), |f i s| ≤ 2) ∧
      (∀ x ∈ Icc L (T i), f i x = 1 + terminalValue (p i) (E i) (f i) L (T i) x) ∧
      (∫ s in L..T i, |E i s| / p i s) ≤ 1 ∧
      (∫ s in M..T i, |E i s| / p i s) ≤ r M) :
    TendstoUniformlyOn f v l (Icc L K) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε₁₆ : 0 < ε / 16 := div_pos hε (by norm_num)
  obtain ⟨M, hMK, hMr⟩ := ((eventually_ge_atTop (max L K)).and
    ((Metric.tendsto_nhds.mp hr) (ε / 16) hε₁₆)).exists
  have hLM : L ≤ M := (le_max_left _ _).trans hMK
  have hKM : K ≤ M := (le_max_right _ _).trans hMK
  have hrM : r M < ε / 16 := (le_abs_self (r M)).trans_lt (by
    simpa only [Real.dist_eq, sub_zero] using hMr)
  have hop := eventually_terminalOperator_norm_sub_lt hLM (hpconv M hLM) (hEconv M hLM)
    hq.continuousOn hH.continuousOn (fun x _ => hq0 x) hε₁₆
  filter_upwards [hdata M hLM, hop] with i hdatai hopi
  obtain ⟨hMT, hpi, hEi, hfi, hposi, hbi, hfixi, hmi, hti⟩ := hdatai
  let sub : Icc L M ⊆ Icc L (T i) := Icc_subset_Icc le_rfl hMT
  have hm : (∫ s in L..M, |E i s| / p i s) ≤ 1 :=
    (weighted_mass_mono le_rfl hLM hMT hpi hEi hposi).trans hmi
  have hb := abs_finite_sub_ray_le hLM hMT hpi hEi hfi hposi hq hq0 hH hv hi
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)
    (fun s hs => hbi s ⟨hLM.trans hs.1, hs.2⟩) hbound₀
    (fun x hx => hfixi x (sub hx)) (fun x hx => hfix₀ x hx.1) hm
  have ho := hopi (hpi.mono sub) (hEi.mono sub) (fun x hx => hposi x (sub hx))
  intro x hx
  have hxb := hb x ⟨hx.1, hx.2.trans hKM⟩
  norm_num only [div_self (by norm_num : (2 : ℝ) ≠ 0), mul_one] at hxb
  have ht : (∫ s in M..T i, |E i s| / p i s) < ε / 16 := hti.trans_lt hrM
  have ht₀ : (∫ s in Ici M, |H s| / q s) < ε / 16 := (htail₀ M hLM).trans_lt hrM
  rw [Real.dist_eq, abs_sub_comm]
  linarith only [hxb, ho, ht, ht₀, hε]

end GiantVortex.TerminalWKB
end
