module

public import GiantVortex.FiniteWeberOperatorParameterContinuity

/-! Fixed-window coefficient families extend jointly continuously, and their
actual terminal operators vary continuously in the coefficient norms. -/

public section
open Set
namespace GiantVortex.FiniteWeberVolterra

theorem continuous_intervalExtend_family {A : Type*} [TopologicalSpace A]
    {L M : ℝ} (hLM : L ≤ M) (f : A → C(Icc L M, ℝ)) (hf : Continuous f) :
    Continuous (fun z : A × ℝ => intervalExtend hLM (f z.1) z.2) := by
  exact continuous_eval.comp ((hf.comp continuous_fst).prodMk
    ((continuous_projIcc (h := hLM)).comp continuous_snd))

theorem continuous_interval_terminalOperator {A : Type*} [TopologicalSpace A]
    {L M : ℝ} (hLM : L ≤ M) (p E : A → C(Icc L M, ℝ))
    (hp : Continuous p) (hE : Continuous E) (hp0 : ∀ a (x : Icc L M), 0 < p a x) :
    Continuous (fun a => terminalOperator
      (p := intervalExtend hLM (p a)) (E := intervalExtend hLM (E a)) hLM
      (continuous_intervalExtend hLM (p a)).continuousOn
      (continuous_intervalExtend hLM (E a)).continuousOn
      (fun x _ => hp0 a (projIcc L M hLM x))) := by
  exact continuous_terminalOperator (fun a => intervalExtend hLM (p a))
    (fun a => intervalExtend hLM (E a)) (continuous_intervalExtend_family hLM p hp)
    (continuous_intervalExtend_family hLM E hE) (fun a x => hp0 a (projIcc L M hLM x)) hLM

end GiantVortex.FiniteWeberVolterra
end
