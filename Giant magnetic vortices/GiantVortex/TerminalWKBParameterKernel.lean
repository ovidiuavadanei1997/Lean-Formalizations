module

public import GiantVortex.TerminalWKBKernel
import GiantVortex.LeftlineActualKernelParameterContinuityV1

/-! Joint parameter continuity of the actual action and the literal terminal kernels. -/

public section
open Set Real MeasureTheory
namespace GiantVortex.TerminalWKB

theorem action_joint_continuous {A : Type*} [TopologicalSpace A]
    (p : A → ℝ → ℝ) (hp : Continuous (fun z : A × ℝ => p z.1 z.2)) (L : ℝ) :
    Continuous (fun z : A × ℝ => FiniteWeber.action (p z.1) L z.2) := by
  exact
    let hF := ActualKernelParameterContinuity.interval_primitive_joint_continuous p hp
    (hF.sub (hF.comp (continuous_fst.prodMk continuous_const))).congr (fun z =>
      let hc : Continuous (p z.1) := hp.comp (continuous_const.prodMk continuous_id)
      sub_eq_iff_eq_add.mpr
        ((intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 L) (hc.intervalIntegrable L z.2)).symm.trans (add_comm _ _)))

theorem causalKernel_joint_continuous {A : Type*} [TopologicalSpace A]
    (p : A → ℝ → ℝ) (hp : Continuous (fun z : A × ℝ => p z.1 z.2))
    (hp0 : ∀ a x, p a x ≠ 0) (L : ℝ) :
    Continuous (fun z : A × (ℝ × ℝ) => causalKernel (p z.1) L z.2.1 z.2.2) := by
  exact
    let hS := action_joint_continuous p hp L
    let hx := hS.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    let hs := hS.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    let hps := hp.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    (continuous_const.sub (continuous_exp.comp (continuous_const.mul ((hs.sub hx).max continuous_const)))).div
      (continuous_const.mul hps) (fun z => mul_ne_zero (ne_of_gt zero_lt_two) (hp0 z.1 z.2.2))

theorem reflectedKernel_joint_continuous {A : Type*} [TopologicalSpace A]
    (p E : A → ℝ → ℝ) (hp : Continuous (fun z : A × ℝ => p z.1 z.2))
    (hp0 : ∀ a x, p a x ≠ 0) (hE : Continuous (fun z : A × ℝ => E z.1 z.2)) (L : ℝ) :
    Continuous (fun z : A × (ℝ × ℝ) => reflectedKernel (p z.1) (E z.1) L z.2.1 z.2.2) := by
  exact ((causalKernel_joint_continuous p hp hp0 L).comp
    (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).neg.prodMk (continuous_snd.comp continuous_snd).neg))).mul
    (hE.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd).neg))

end GiantVortex.TerminalWKB
end
