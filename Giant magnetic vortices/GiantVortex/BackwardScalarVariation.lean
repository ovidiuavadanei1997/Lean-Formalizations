module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite terminal-value identity for a scalar linear error equation. -/

public section
open Set MeasureTheory
namespace GiantVortex

theorem backward_scalar_variation {f a g : ℝ → ℝ} {s T : ℝ} (hsT : s ≤ T)
    (hf : ContinuousOn f (Icc s T)) (ha : ContinuousOn a (Icc s T))
    (hg : ContinuousOn g (Icc s T))
    (hd : ∀ x ∈ Ioo s T, HasDerivAt f (a x * f x - g x) x) :
    f s = Real.exp (-(∫ t in s..T, a t)) * f T +
      ∫ t in s..T, Real.exp (-(∫ v in s..t, a v)) * g t := by
  let k : ℝ → ℝ := fun t => Real.exp (-(∫ v in s..t, a v))
  have hi : IntervalIntegrable a volume s T :=
    ContinuousOn.intervalIntegrable_of_Icc hsT ha
  have hprim : ContinuousOn (fun t => ∫ v in s..t, a v) (Icc s T) := by
    simpa only [uIcc_of_le hsT] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hk : ContinuousOn k (Icc s T) :=
    Real.continuous_exp.comp_continuousOn hprim.neg
  have hkd : ∀ x ∈ Ioo s T, HasDerivAt k (-a x * k x) x := by
    intro x hx
    have hix : IntervalIntegrable a volume s x :=
      ContinuousOn.intervalIntegrable_of_Icc hx.1.le
        (ha.mono (fun t ht => ⟨ht.1, ht.2.trans hx.2.le⟩))
    have hmeas := (ha.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
      (μ := volume) isOpen_Ioo x hx
    have hder := intervalIntegral.integral_hasDerivAt_right hix hmeas
      (ha.continuousAt (Icc_mem_nhds hx.1 hx.2))
    convert hder.neg.exp using 1
    dsimp only [k, Pi.neg_apply]
    ring
  have hproduct : ∀ x ∈ Ioo s T,
      HasDerivAt (fun t => k t * f t) (-(k x * g x)) x := by
    intro x hx
    convert (hkd x hx).mul (hd x hx) using 1
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsT
    (hk.mul hf) hproduct (ContinuousOn.intervalIntegrable_of_Icc hsT (hk.mul hg).neg)
  have hself : k s = 1 := by
    dsimp only [k]
    rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero]
  simp only [intervalIntegral.integral_neg, Pi.mul_apply, hself, one_mul] at hFTC
  change f s = k T * f T + ∫ t in s..T, k t * g t
  linarith only [hFTC]

end GiantVortex
end
