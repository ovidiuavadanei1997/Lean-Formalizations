module

public import GiantVortex.TerminalWKBImproperKernel
public import GiantVortex.TerminalWKBKernel
public import GiantVortex.FiniteWeberVolterraSlopeKernels

/-! Integrability of both terminal kernels on the original right ray. -/

public section
open Set MeasureTheory
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberVolterra
namespace GiantVortex.TerminalWKB

theorem continuous_terminalKernels {p : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, p s ≠ 0) (L x : ℝ) :
    Continuous (terminalKernel p L x) ∧ Continuous (terminalSlopeKernel p L x) := by
  have hS : Continuous (action p L) := continuous_iff_continuousAt.mpr fun s =>
    (hp.integral_hasStrictDerivAt L s).hasDerivAt.continuousAt
  have he : Continuous (fun s => Real.exp (-2 * (action p L s - action p L x))) :=
    Real.continuous_exp.comp (continuous_const.mul (hS.sub continuous_const))
  exact ⟨(continuous_const.sub he).div (continuous_const.mul hp)
    (fun s => mul_ne_zero (ne_of_gt zero_lt_two) (hp0 s)),
    he.div (continuous_const.mul hp)
      (fun s => mul_ne_zero (ne_of_gt zero_lt_two) (hp0 s))⟩

theorem integrableOn_terminalKernels {p E f : ℝ → ℝ} {M F : ℝ}
    (hp : Continuous p) (hp0 : ∀ s, 0 < p s) (hE : Continuous E)
    (hf : Continuous f) (hi : IntegrableOn (fun s => |E s| / p s) (Ici M))
    (hbound : ∀ s ∈ Ici M, |f s| ≤ F) (L x : ℝ) (hx : x ≤ M) :
    IntegrableOn (fun s => terminalKernel p L x s * E s * f s) (Ici M) ∧
    IntegrableOn (fun s => terminalSlopeKernel p L x s * E s * f s) (Ici M) := by
  have hc := continuous_terminalKernels hp (fun s => (hp0 s).ne') L x
  have hS (s : ℝ) (hs : s ∈ Ici M) : action p L x ≤ action p L s :=
    monotone_action hp (fun t => (hp0 t).le) L (hx.trans hs)
  exact ⟨integrableOn_kernel_product measurableSet_Ici hi
    ((hc.1.mul hE).mul hf).aestronglyMeasurable (fun s _ => hp0 s)
    (fun s hs => terminalKernel_bounds (hS s hs) (hp0 s)) hbound,
    integrableOn_kernel_product measurableSet_Ici hi
      ((hc.2.mul hE).mul hf).aestronglyMeasurable (fun s _ => hp0 s)
      (fun s hs => terminalSlopeKernel_bounds (hS s hs) (hp0 s)) hbound⟩

end GiantVortex.TerminalWKB
end
