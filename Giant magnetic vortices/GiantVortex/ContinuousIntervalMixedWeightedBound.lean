module

public import GiantVortex.ContinuousIntervalMixedResponse
public import GiantVortex.ScalarMixedKernelJetIntegral
public import GiantVortex.GaussianWeightedConvolution
public import GiantVortex.GaussianIntervalWeight
public import GiantVortex.IntervalWeightedNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Conditional Gaussian norm bounds for the literal mixed interval operator. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.IntervalGaussian

/-- The literal Gaussian source norm is nonnegative. -/
theorem sourceNorm_nonneg {K T : ℝ} (ha : -1 < K) (c p : ℝ)
    (F : C(Icc K T, ℝ)) : 0 ≤ sourceNorm ha c p F := by
  exact IntervalC1.sourceNorm_nonneg _ _ F

/-- Pointwise extraction from the literal Gaussian source norm. -/
theorem abs_le_sourceNorm_polynomial_weight {K T : ℝ} (ha : -1 < K) (c p : ℝ)
    (F : C(Icc K T, ℝ)) (x : Icc K T) :
    |F x| ≤ sourceNorm ha c p F * (1 + (x : ℝ)) ^ (p + 1) *
      Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2)) := by
  have hb : 0 < 1 + (x : ℝ) := by linarith only [ha, x.property.1]
  have hh := IntervalC1.abs_le_sourceNorm_mul (derivativeWeight ha c p)
    (derivativeWeight_pos ha c p) F x
  change |F x| ≤ sourceNorm ha c p F *
    ((1 + (x : ℝ)) * ((1 + (x : ℝ)) ^ p * Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2)))) at hh
  rw [Real.rpow_add_one hb.ne']
  convert hh using 1
  ring

end GiantVortex.IntervalGaussian

namespace GiantVortex.IntervalC1

/-- Evaluation of the constructed intrinsic velocity is the literal split first jet. -/
theorem velocity_mixedIntegralResponse {K T : ℝ} (hKT : K ≤ T)
    (d ell : Jet K T) (F : C(Icc K T, ℝ)) (x : Icc K T) :
    velocity (mixedIntegralResponse hKT d ell F) x =
      ScalarMixedGreenCalculus.responseJet (IccExtend hKT (value d))
        (IccExtend hKT (velocity d)) (IccExtend hKT (value ell))
        (IccExtend hKT (velocity ell)) (IccExtend hKT F) K T x := rfl

/-- Value and normalized first-jet kernel envelopes bound the literal mixed operator.
This is a conditional generic estimate for every continuous forcing on the interval. -/
theorem mixedIntegralOperator_gaussian_jetNorm_le {K T c p C : ℝ}
    (hKT : K < T) (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p)
    (hpcut : p ≤ c * K ^ 2) (hC : 0 ≤ C) (d ell : Jet K T)
    (hvalue : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T,
      |ScalarMixedKernelIntegral.kernel (IccExtend hKT.le (value d))
        (IccExtend hKT.le (value ell)) x s| ≤
      C / (1 + min x s) * Real.exp (-2 * c * |x ^ 2 - s ^ 2|))
    (hjet : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T,
      |ScalarMixedKernelIntegral.jetKernel (IccExtend hKT.le (value d))
        (IccExtend hKT.le (velocity d)) (IccExtend hKT.le (value ell))
        (IccExtend hKT.le (velocity ell)) x s| / (1 + x) ≤
      C / (1 + min x s) * Real.exp (-2 * c * |x ^ 2 - s ^ 2|))
    (F : C(Icc K T, ℝ)) :
    IntervalGaussian.jetNorm (by linarith only [hK]) c p
      (mixedIntegralOperator hKT d ell F) ≤
      (8 * C / (c * K)) * IntervalGaussian.sourceNorm (by linarith only [hK]) c p F := by
  let ha : -1 < K := by linarith only [hK]
  let M : ℝ := IntervalGaussian.sourceNorm ha c p F
  let A : ℝ := (4 * C / (c * K)) * M
  let z : Jet K T := mixedIntegralOperator hKT d ell F
  let d0 : ℝ → ℝ := IccExtend hKT.le (value d)
  let dp0 : ℝ → ℝ := IccExtend hKT.le (velocity d)
  let ell0 : ℝ → ℝ := IccExtend hKT.le (value ell)
  let ellp0 : ℝ → ℝ := IccExtend hKT.le (velocity ell)
  let F0 : ℝ → ℝ := IccExtend hKT.le F
  change IntervalGaussian.jetNorm ha c p z ≤ (8 * C / (c * K)) * M
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hM : 0 ≤ M := IntervalGaussian.sourceNorm_nonneg ha c p F
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hd0 : ContinuousOn d0 (Icc K T) :=
    ((value d).continuous.Icc_extend' (h := hKT.le)).continuousOn
  have hell0 : ContinuousOn ell0 (Icc K T) :=
    ((value ell).continuous.Icc_extend' (h := hKT.le)).continuousOn
  have hF0 : ContinuousOn F0 (Icc K T) :=
    (F.continuous.Icc_extend' (h := hKT.le)).continuousOn
  have hforce : ∀ s ∈ Icc K T, |F0 s| ≤
      M * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2)) := by
    intro s hs
    dsimp only [F0]
    rw [IccExtend_of_mem hKT.le F hs]
    exact IntervalGaussian.abs_le_sourceNorm_polynomial_weight ha c p F ⟨s, hs⟩
  have hcoef : ∀ x ∈ Icc K T, (4 * C * M / c) / (1 + x) ≤ A := by
    intro x hx
    have hh := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * C * M / c) hKpos
      (by linarith only [hx.1] : K ≤ 1 + x)
    have heq : (4 * C * M / c) / K = A := by
      dsimp only [A]
      field_simp [hc.ne', hKpos.ne']
    exact hh.trans_eq heq
  have hvPoint : ∀ x : Icc K T, |value z x| ≤ A * IntervalGaussian.weight ha c p x := by
    intro x
    have hv := GaussianInterval.gaussian_weighted_convolution_bound_of_continuousOn
      hC hM hc hp hK hpcut x.property
      (ScalarMixedKernelIntegral.continuousOn_kernel (x := (x : ℝ)) hd0 hell0)
      hF0 (hvalue (x : ℝ) x.property) hforce
    have hid : (∫ s in K..T, ScalarMixedKernelIntegral.kernel d0 ell0 x s * F0 s) = value z x := by
      change ScalarMixedKernelIntegral.integralResponse d0 ell0 F0 K T x =
        value (mixedIntegralResponse hKT.le d ell F) x
      rw [value_mixedIntegralResponse]
      exact ScalarMixedKernelIntegral.integralResponse_eq_response hd0 hell0 hF0 x.property
    calc
      |value z x| = |∫ s in K..T, ScalarMixedKernelIntegral.kernel d0 ell0 x s * F0 s| :=
        congrArg abs hid.symm
      _ ≤ (4 * C * M / c) / (1 + (x : ℝ)) * (1 + (x : ℝ)) ^ p *
          Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2)) := hv
      _ = (4 * C * M / c) / (1 + (x : ℝ)) * IntervalGaussian.weight ha c p x := by
        dsimp only [IntervalGaussian.weight, ContinuousMap.coe_mk]
        ring
      _ ≤ A * IntervalGaussian.weight ha c p x :=
        mul_le_mul_of_nonneg_right (hcoef x x.property) (IntervalGaussian.weight_pos ha c p x).le
  have hjetInt : ∀ x : Icc K T,
      IntervalIntegrable (fun s => ScalarMixedKernelIntegral.jetKernel d0 dp0 ell0 ellp0 x s /
        (1 + (x : ℝ)) * F0 s) volume K T := by
    intro x
    have hi := ScalarMixedKernelIntegral.intervalIntegrable_jetKernel_mul
      (dp := dp0) (ellp := ellp0) hd0 hell0 hF0 x.property
    have heq : (fun s => ScalarMixedKernelIntegral.jetKernel d0 dp0 ell0 ellp0 x s /
        (1 + (x : ℝ)) * F0 s) =
        (fun s => (ScalarMixedKernelIntegral.jetKernel d0 dp0 ell0 ellp0 x s * F0 s) /
          (1 + (x : ℝ))) := by
      funext s
      ring
    rw [heq]
    exact hi.div_const (1 + (x : ℝ))
  have hjetID : ∀ x : Icc K T,
      (∫ s in K..T, ScalarMixedKernelIntegral.jetKernel d0 dp0 ell0 ellp0 x s /
        (1 + (x : ℝ)) * F0 s) = velocity z x / (1 + (x : ℝ)) := by
    intro x
    have heq : (fun s => ScalarMixedKernelIntegral.jetKernel d0 dp0 ell0 ellp0 x s /
        (1 + (x : ℝ)) * F0 s) =
        (fun s => (ScalarMixedKernelIntegral.jetKernel d0 dp0 ell0 ellp0 x s * F0 s) /
          (1 + (x : ℝ))) := by
      funext s
      ring
    rw [heq, intervalIntegral.integral_div]
    have hid : (∫ s in K..T, ScalarMixedKernelIntegral.jetKernel d0 dp0 ell0 ellp0 x s * F0 s) =
        velocity z x := by
      change (∫ s in K..T, ScalarMixedKernelIntegral.jetKernel d0 dp0 ell0 ellp0 x s * F0 s) =
        velocity (mixedIntegralResponse hKT.le d ell F) x
      rw [velocity_mixedIntegralResponse]
      exact ScalarMixedKernelIntegral.integral_jetKernel_eq_responseJet hd0 hell0 hF0 x.property
    exact congrArg (fun v : ℝ => v / (1 + (x : ℝ))) hid
  have hjetEnvelope : ∀ x : Icc K T, ∀ s ∈ Icc K T,
      |ScalarMixedKernelIntegral.jetKernel d0 dp0 ell0 ellp0 x s / (1 + (x : ℝ))| ≤
        C / (1 + min (x : ℝ) s) * Real.exp (-2 * c * |(x : ℝ) ^ 2 - s ^ 2|) := by
    intro x s hs
    have hb : 0 < 1 + (x : ℝ) := by linarith only [hK, x.property.1]
    rw [abs_div, abs_of_pos hb]
    exact hjet x x.property s hs
  have hdPoint : ∀ x : Icc K T,
      |velocity z x| ≤ A * IntervalGaussian.derivativeWeight ha c p x := by
    intro x
    have hb : 0 < 1 + (x : ℝ) := by linarith only [hK, x.property.1]
    have hj := GaussianInterval.gaussian_weighted_convolution_bound
      hC hM hc hp hK hpcut x.property (hjetInt x) (hjetEnvelope x) hforce
    rw [hjetID x, abs_div, abs_of_pos hb] at hj
    have hn : |velocity z x| / (1 + (x : ℝ)) ≤ A * IntervalGaussian.weight ha c p x := by
      calc
        _ ≤ (4 * C * M / c) / (1 + (x : ℝ)) * (1 + (x : ℝ)) ^ p *
            Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2)) := hj
        _ = (4 * C * M / c) / (1 + (x : ℝ)) * IntervalGaussian.weight ha c p x := by
          dsimp only [IntervalGaussian.weight, ContinuousMap.coe_mk]
          ring
        _ ≤ A * IntervalGaussian.weight ha c p x :=
          mul_le_mul_of_nonneg_right (hcoef x x.property) (IntervalGaussian.weight_pos ha c p x).le
    have hm := (div_le_iff₀ hb).1 hn
    calc
      |velocity z x| ≤ (A * IntervalGaussian.weight ha c p x) * (1 + (x : ℝ)) := hm
      _ = A * IntervalGaussian.derivativeWeight ha c p x := by
        dsimp only [IntervalGaussian.derivativeWeight, ContinuousMap.coe_mk]
        ring
  have hn := jetNorm_le (IntervalGaussian.weight ha c p) (IntervalGaussian.derivativeWeight ha c p)
    (IntervalGaussian.weight_pos ha c p) (IntervalGaussian.derivativeWeight_pos ha c p)
    z hA hA hvPoint hdPoint
  change IntervalGaussian.jetNorm ha c p z ≤ A + A at hn
  have hconst : A + A = (8 * C / (c * K)) * M := by
    dsimp only [A]
    ring
  exact hn.trans_eq hconst

end GiantVortex.IntervalC1
end
