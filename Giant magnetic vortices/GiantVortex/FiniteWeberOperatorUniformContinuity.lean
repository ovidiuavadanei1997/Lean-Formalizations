module

public import GiantVortex.FiniteWeberIntervalParameterContinuity
public import GiantVortex.FiniteWeberOperatorCongruence
import Mathlib.Tactic.Linarith

/-! Operator continuity for literal coefficient functions. Continuity and
positivity of approximants may be supplied only once their index is large. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.FiniteWeberVolterra

theorem terminalOperator_near_of_uniform {L M : ℝ} (hLM : L ≤ M)
    {p₀ E₀ : ℝ → ℝ} (hp₀ : ContinuousOn p₀ (Icc L M))
    (hE₀ : ContinuousOn E₀ (Icc L M)) (hpos₀ : ∀ x ∈ Icc L M, 0 < p₀ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (p E : ℝ → ℝ) (hp : ContinuousOn p (Icc L M))
      (hE : ContinuousOn E (Icc L M)) (hpos : ∀ x ∈ Icc L M, 0 < p x),
      (∀ x ∈ Icc L M, dist (p x) (p₀ x) < δ) →
      (∀ x ∈ Icc L M, dist (E x) (E₀ x) < δ) →
      ‖terminalOperator hLM hp hE hpos - terminalOperator hLM hp₀ hE₀ hpos₀‖ < ε := by
  let S : Set (C(Icc L M, ℝ) × C(Icc L M, ℝ)) := {z | ∀ x, 0 < z.1 x}
  let p₀c : C(Icc L M, ℝ) := ⟨fun x => p₀ x, hp₀.domRestrict⟩
  let E₀c : C(Icc L M, ℝ) := ⟨fun x => E₀ x, hE₀.domRestrict⟩
  let z₀ : S := ⟨(p₀c, E₀c), fun x => hpos₀ x x.property⟩
  let op : S → (C(Icc L M, ℝ) →L[ℝ] C(Icc L M, ℝ)) := fun z =>
    terminalOperator (p := intervalExtend hLM z.val.1) (E := intervalExtend hLM z.val.2) hLM
      (continuous_intervalExtend hLM z.val.1).continuousOn
      (continuous_intervalExtend hLM z.val.2).continuousOn
      (fun x _ => z.property (projIcc L M hLM x))
  have hc : Continuous op := continuous_interval_terminalOperator hLM (fun z : S => z.val.1) (fun z : S => z.val.2)
    (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
    (fun z x => z.property x)
  obtain ⟨δ, hδ, hnear⟩ := (Metric.continuousAt_iff (f := op) (a := z₀)).mp hc.continuousAt ε hε
  refine ⟨δ / 2, half_pos hδ, fun p E hp hE hpos hpnear hEnear => ?_⟩
  let pc : C(Icc L M, ℝ) := ⟨fun x => p x, hp.domRestrict⟩
  let Ec : C(Icc L M, ℝ) := ⟨fun x => E x, hE.domRestrict⟩
  let z : S := ⟨(pc, Ec), fun x => hpos x x.property⟩
  have hd : dist z z₀ < δ := by
    change max (dist pc p₀c) (dist Ec E₀c) < δ
    have hdp : dist pc p₀c ≤ δ / 2 := (ContinuousMap.dist_le (half_pos hδ).le).2
      (fun x => (hpnear x x.property).le)
    have hdE : dist Ec E₀c ≤ δ / 2 := (ContinuousMap.dist_le (half_pos hδ).le).2
      (fun x => (hEnear x x.property).le)
    exact (max_le hdp hdE).trans_lt (half_lt_self hδ)
  have hr := hnear hd
  have hop : terminalOperator hLM hp hE hpos = terminalOperator
      (p := intervalExtend hLM pc) (E := intervalExtend hLM Ec) hLM
      (continuous_intervalExtend hLM pc).continuousOn
      (continuous_intervalExtend hLM Ec).continuousOn
      (fun x _ => hpos (projIcc L M hLM x) (projIcc L M hLM x).property) :=
    terminalOperator_congr hLM hp (continuous_intervalExtend hLM pc).continuousOn hE
      (continuous_intervalExtend hLM Ec).continuousOn hpos _
      (fun x hx => (intervalExtend_apply hLM pc hx).symm)
      (fun x hx => (intervalExtend_apply hLM Ec hx).symm)
  have hop₀ : terminalOperator hLM hp₀ hE₀ hpos₀ = terminalOperator
      (p := intervalExtend hLM p₀c) (E := intervalExtend hLM E₀c) hLM
      (continuous_intervalExtend hLM p₀c).continuousOn
      (continuous_intervalExtend hLM E₀c).continuousOn
      (fun x _ => hpos₀ (projIcc L M hLM x) (projIcc L M hLM x).property) :=
    terminalOperator_congr hLM hp₀ (continuous_intervalExtend hLM p₀c).continuousOn hE₀
      (continuous_intervalExtend hLM E₀c).continuousOn hpos₀ _
      (fun x hx => (intervalExtend_apply hLM p₀c hx).symm)
      (fun x hx => (intervalExtend_apply hLM E₀c hx).symm)
  rw [hop, hop₀]
  rw [dist_eq_norm (op z) (op z₀)] at hr
  exact hr

theorem eventually_terminalOperator_norm_sub_lt {ι : Type*} {l : Filter ι}
    {L M : ℝ} (hLM : L ≤ M) {p E : ι → ℝ → ℝ} {p₀ E₀ : ℝ → ℝ}
    (hp : TendstoUniformlyOn p p₀ l (Icc L M))
    (hE : TendstoUniformlyOn E E₀ l (Icc L M))
    (hp₀ : ContinuousOn p₀ (Icc L M)) (hE₀ : ContinuousOn E₀ (Icc L M))
    (hpos₀ : ∀ x ∈ Icc L M, 0 < p₀ x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ (hpi : ContinuousOn (p i) (Icc L M))
      (hEi : ContinuousOn (E i) (Icc L M)) (hpos : ∀ x ∈ Icc L M, 0 < p i x),
      ‖terminalOperator hLM hpi hEi hpos - terminalOperator hLM hp₀ hE₀ hpos₀‖ < ε := by
  obtain ⟨δ, hδ, hnear⟩ := terminalOperator_near_of_uniform hLM hp₀ hE₀ hpos₀ hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hp) δ hδ,
    (Metric.tendstoUniformlyOn_iff.mp hE) δ hδ] with i hpi hEi
  intro hpc hEc hpos
  exact hnear (p i) (E i) hpc hEc hpos
    (fun x hx => by simpa only [dist_comm] using hpi x hx)
    (fun x hx => by simpa only [dist_comm] using hEi x hx)

end GiantVortex.FiniteWeberVolterra
end
