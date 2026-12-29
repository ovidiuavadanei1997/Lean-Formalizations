module

public import GiantVortex.FiniteWeberIntervalParameterContinuity
public import GiantVortex.FiniteWeberVolterraSlopeKernels

/-! Continuity of the actual truncated endpoint-derivative functional.
This uses the differentiated terminal Volterra kernel from the manuscript. -/

public section
open Set MeasureTheory Real
open GiantVortex.FiniteWeber
namespace GiantVortex.FiniteWeberVolterra

theorem continuous_terminalSlope_base {A : Type*} [TopologicalSpace A]
    (p E f : A → ℝ → ℝ) (hp : Continuous (fun z : A × ℝ => p z.1 z.2))
    (hE : Continuous (fun z : A × ℝ => E z.1 z.2))
    (hf : Continuous (fun z : A × ℝ => f z.1 z.2))
    (hp0 : ∀ a x, p a x ≠ 0) (L M : ℝ) :
    Continuous (fun a => terminalSlope (p a) (E a) (f a) L M L) := by
  let k := fun a s => exp (-2 * action (p a) L s) / (2 * p a s) * E a s * f a s
  have hk : Continuous (fun z : A × ℝ => k z.1 z.2) :=
    (((continuous_exp.comp (continuous_const.mul (TerminalWKB.action_joint_continuous p hp L))).div
      (continuous_const.mul hp) (fun z => mul_ne_zero two_ne_zero (hp0 z.1 z.2))).mul hE).mul hf
  have hI : Continuous (fun a => ∫ s in L..M, k a s) :=
    (TerminalWKB.action_joint_continuous k hk L).comp (continuous_id.prodMk continuous_const)
  have hc : Continuous (fun a => -(2 * p a L) * ∫ s in L..M, k a s) := ((continuous_const.mul
    (hp.comp (continuous_id.prodMk (continuous_const (y := L))))).neg).mul hI
  refine hc.congr (fun a => ?_)
  rw [terminalSlope_eq_integral]
  simp only [terminalSlopeKernel, action, intervalIntegral.integral_same, sub_zero, k]

theorem continuous_interval_terminalSlope_base {A : Type*} [TopologicalSpace A]
    {L M : ℝ} (hLM : L ≤ M) (p E f : A → C(Icc L M, ℝ))
    (hp : Continuous p) (hE : Continuous E) (hf : Continuous f)
    (hp0 : ∀ a (x : Icc L M), 0 < p a x) :
    Continuous (fun a => terminalSlope (intervalExtend hLM (p a))
      (intervalExtend hLM (E a)) (intervalExtend hLM (f a)) L M L) := by
  exact continuous_terminalSlope_base _ _ _ (continuous_intervalExtend_family hLM p hp)
    (continuous_intervalExtend_family hLM E hE) (continuous_intervalExtend_family hLM f hf)
    (fun a x => (hp0 a (projIcc L M hLM x)).ne') L M

theorem terminalSlope_congr_base {p q E H f v : ℝ → ℝ} {L M : ℝ}
    (hLM : L ≤ M) (hpq : EqOn p q (Icc L M)) (hEH : EqOn E H (Icc L M))
    (hfv : EqOn f v (Icc L M)) :
    terminalSlope p E f L M L = terminalSlope q H v L M L := by
  rw [terminalSlope_eq_integral, terminalSlope_eq_integral, hpq ⟨le_rfl, hLM⟩]
  apply congrArg (fun z : ℝ => -(2 * q L) * z)
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc L M := by simpa only [uIcc_of_le hLM] using hs
  have haction : action p L s = action q L s :=
    intervalIntegral.integral_congr (fun t ht => hpq
      ⟨(uIcc_of_le hs'.1 ▸ ht).1, (uIcc_of_le hs'.1 ▸ ht).2.trans hs'.2⟩)
  dsimp only
  rw [terminalSlopeKernel, terminalSlopeKernel, haction, hpq hs', hEH hs', hfv hs']
  simp only [action, intervalIntegral.integral_same]

end GiantVortex.FiniteWeberVolterra
end
