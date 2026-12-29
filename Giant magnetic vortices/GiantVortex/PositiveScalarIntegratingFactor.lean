module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! The actual exponential integrating factor on the positive radial coordinate. -/

public section
open Set MeasureTheory
namespace GiantVortex.PositiveScalarIntegratingFactor

@[expose] noncomputable def kernel (π : ℝ → ℝ) (L u : ℝ) : ℝ :=
  Real.exp (2 * ∫ t in L..u, π t)

theorem kernel_pos (π : ℝ → ℝ) (L u : ℝ) : 0 < kernel π L u := Real.exp_pos _

theorem kernel_self (π : ℝ → ℝ) (L : ℝ) : kernel π L L = 1 := by
  simp only [kernel, intervalIntegral.integral_same, mul_zero, Real.exp_zero]

theorem kernel_hasDerivAt {π : ℝ → ℝ} (hπ : ContinuousOn π (Ioi 0))
    {L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    HasDerivAt (kernel π L) (2 * π u * kernel π L u) u := by
  have hi : IntervalIntegrable π volume L u :=
    (hπ.mono (fun _ ht => (lt_min hL hu).trans_le ht.1)).intervalIntegrable
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hπ.stronglyMeasurableAtFilter isOpen_Ioi u hu)
    (hπ.continuousAt (isOpen_Ioi.mem_nhds hu))
  change HasDerivAt (fun t => Real.exp (2 * ∫ v in L..t, π v))
    (2 * π u * Real.exp (2 * ∫ v in L..u, π v)) u
  convert (hd.const_mul 2).exp using 1
  ring

end GiantVortex.PositiveScalarIntegratingFactor
end
