module

public import GiantVortex.FiniteWeberIntervalParameterContinuity

/-! Convergence of actual fixed-window operators from convergence of the
positive coefficient functions in their uniform norms. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.FiniteWeberVolterra

theorem terminalOperator_tendsto {ι : Type*} {l : Filter ι} {L M : ℝ} (hLM : L ≤ M)
    (p E : ι → C(Icc L M, ℝ)) (p₀ E₀ : C(Icc L M, ℝ))
    (hp : Tendsto p l (𝓝 p₀)) (hE : Tendsto E l (𝓝 E₀))
    (hpos : ∀ i (x : Icc L M), 0 < p i x) (hpos₀ : ∀ x : Icc L M, 0 < p₀ x) :
    Tendsto (fun i => terminalOperator
      (p := intervalExtend hLM (p i)) (E := intervalExtend hLM (E i)) hLM
      (continuous_intervalExtend hLM (p i)).continuousOn
      (continuous_intervalExtend hLM (E i)).continuousOn
      (fun x _ => hpos i (projIcc L M hLM x))) l
      (𝓝 (terminalOperator
        (p := intervalExtend hLM p₀) (E := intervalExtend hLM E₀) hLM
        (continuous_intervalExtend hLM p₀).continuousOn
        (continuous_intervalExtend hLM E₀).continuousOn
        (fun x _ => hpos₀ (projIcc L M hLM x)))) := by
  let S : Set (C(Icc L M, ℝ) × C(Icc L M, ℝ)) := {z | ∀ x, 0 < z.1 x}
  have hc := continuous_interval_terminalOperator hLM (fun a : S => a.val.1) (fun a : S => a.val.2)
    (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
    (fun a x => a.property x)
  have ht : Tendsto (fun i => (⟨(p i, E i), hpos i⟩ : S)) l
      (𝓝 (⟨(p₀, E₀), hpos₀⟩ : S)) := tendsto_subtype_rng.mpr (hp.prodMk_nhds hE)
  have hr := (hc.tendsto (⟨(p₀, E₀), hpos₀⟩ : S)).comp ht
  simpa only [Function.comp_def] using hr

end GiantVortex.FiniteWeberVolterra
end
