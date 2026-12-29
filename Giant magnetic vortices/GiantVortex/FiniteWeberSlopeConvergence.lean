module

public import GiantVortex.FiniteWeberSlopeContinuity
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Fixed-truncation convergence of the differentiated Volterra integral
from uniform coefficient and factor convergence, with only eventual regularity. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.FiniteWeberVolterra

theorem terminalSlope_near_of_uniform {L M : ℝ} (hLM : L ≤ M)
    {q H v : ℝ → ℝ} (hq : ContinuousOn q (Icc L M)) (hH : ContinuousOn H (Icc L M))
    (hv : ContinuousOn v (Icc L M)) (hq0 : ∀ x ∈ Icc L M, 0 < q x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p E f : ℝ → ℝ,
      ContinuousOn p (Icc L M) → ContinuousOn E (Icc L M) → ContinuousOn f (Icc L M) →
      (∀ x ∈ Icc L M, 0 < p x) →
      (∀ x ∈ Icc L M, dist (p x) (q x) < δ) →
      (∀ x ∈ Icc L M, dist (E x) (H x) < δ) →
      (∀ x ∈ Icc L M, dist (f x) (v x) < δ) →
      |terminalSlope p E f L M L - terminalSlope q H v L M L| < ε := by
  let S : Set (C(Icc L M, ℝ) × (C(Icc L M, ℝ) × C(Icc L M, ℝ))) := {z | ∀ x, 0 < z.1 x}
  let qc : C(Icc L M, ℝ) := ⟨fun x => q x, hq.domRestrict⟩
  let Hc : C(Icc L M, ℝ) := ⟨fun x => H x, hH.domRestrict⟩
  let vc : C(Icc L M, ℝ) := ⟨fun x => v x, hv.domRestrict⟩
  let z₀ : S := ⟨(qc, Hc, vc), fun x => hq0 x x.property⟩
  let slope : S → ℝ := fun z => terminalSlope (intervalExtend hLM z.val.1)
    (intervalExtend hLM z.val.2.1) (intervalExtend hLM z.val.2.2) L M L
  have hc : Continuous slope := continuous_interval_terminalSlope_base hLM
    (fun z : S => z.val.1) (fun z : S => z.val.2.1) (fun z : S => z.val.2.2)
    (continuous_fst.comp continuous_subtype_val)
    ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)
    ((continuous_snd.comp continuous_snd).comp continuous_subtype_val) (fun z x => z.property x)
  obtain ⟨δ, hδ, hnear⟩ := (Metric.continuousAt_iff (f := slope) (a := z₀)).mp hc.continuousAt ε hε
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro p E f hp hE hf hp0 hpnear hEnear hfnear
  let pc : C(Icc L M, ℝ) := ⟨fun x => p x, hp.domRestrict⟩
  let Ec : C(Icc L M, ℝ) := ⟨fun x => E x, hE.domRestrict⟩
  let fc : C(Icc L M, ℝ) := ⟨fun x => f x, hf.domRestrict⟩
  let z : S := ⟨(pc, Ec, fc), fun x => hp0 x x.property⟩
  have hd : dist z z₀ < δ := by
    change max (dist pc qc) (max (dist Ec Hc) (dist fc vc)) < δ
    have hdp : dist pc qc ≤ δ / 2 := (ContinuousMap.dist_le (half_pos hδ).le).2
      (fun x => (hpnear x x.property).le)
    have hdE : dist Ec Hc ≤ δ / 2 := (ContinuousMap.dist_le (half_pos hδ).le).2
      (fun x => (hEnear x x.property).le)
    have hdf : dist fc vc ≤ δ / 2 := (ContinuousMap.dist_le (half_pos hδ).le).2
      (fun x => (hfnear x x.property).le)
    exact (max_le hdp (max_le hdE hdf)).trans_lt (half_lt_self hδ)
  have hleft : terminalSlope p E f L M L = slope z := terminalSlope_congr_base hLM
    (fun x hx => (intervalExtend_apply hLM pc hx).symm)
    (fun x hx => (intervalExtend_apply hLM Ec hx).symm)
    (fun x hx => (intervalExtend_apply hLM fc hx).symm)
  have hright : terminalSlope q H v L M L = slope z₀ := terminalSlope_congr_base hLM
    (fun x hx => (intervalExtend_apply hLM qc hx).symm)
    (fun x hx => (intervalExtend_apply hLM Hc hx).symm)
    (fun x hx => (intervalExtend_apply hLM vc hx).symm)
  rw [hleft, hright]
  exact hnear hd

theorem terminalSlope_tendsto_of_uniformlyOn {ι : Type*} {l : Filter ι}
    {L M : ℝ} (hLM : L ≤ M) {p E f : ι → ℝ → ℝ} {q H v : ℝ → ℝ}
    (hp : TendstoUniformlyOn p q l (Icc L M)) (hE : TendstoUniformlyOn E H l (Icc L M))
    (hf : TendstoUniformlyOn f v l (Icc L M))
    (hq : ContinuousOn q (Icc L M)) (hH : ContinuousOn H (Icc L M))
    (hv : ContinuousOn v (Icc L M)) (hq0 : ∀ x ∈ Icc L M, 0 < q x)
    (hdata : ∀ᶠ i in l, ContinuousOn (p i) (Icc L M) ∧ ContinuousOn (E i) (Icc L M) ∧
      ContinuousOn (f i) (Icc L M) ∧ ∀ x ∈ Icc L M, 0 < p i x) :
    Tendsto (fun i => terminalSlope (p i) (E i) (f i) L M L) l (𝓝 (terminalSlope q H v L M L)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := terminalSlope_near_of_uniform hLM hq hH hv hq0 hε
  filter_upwards [hdata, (Metric.tendstoUniformlyOn_iff.mp hp) δ hδ,
    (Metric.tendstoUniformlyOn_iff.mp hE) δ hδ, (Metric.tendstoUniformlyOn_iff.mp hf) δ hδ]
    with i hi hpi hEi hfi
  exact hnear (p i) (E i) (f i) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
    (fun x hx => by simpa only [dist_comm] using hpi x hx)
    (fun x hx => by simpa only [dist_comm] using hEi x hx)
    (fun x hx => by simpa only [dist_comm] using hfi x hx)

end GiantVortex.FiniteWeberVolterra
end
