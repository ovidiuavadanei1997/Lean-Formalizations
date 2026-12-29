module

public import GiantVortex.ScalarMixedKernelGaussianEstimate
public import GiantVortex.ContinuousIntervalMixedWeightedBound
public import GiantVortex.ContinuousIntervalMixedInverse
import Mathlib.Tactic.Linarith

/-! Gaussian weighted estimates for literal reduction-of-order mixed inverses. -/

noncomputable section
public section
open Set
namespace GiantVortex.ScalarMixedGaussianWeightedBound
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

/-- Literal frame values discharge both kernel premises of the Gaussian convolution estimate. -/
theorem of_frame {K T A B c p : ℝ} {d dp : ℝ → ℝ}
    (hKT : K < T) (hK : 1 ≤ K) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : 0 ≤ p) (hpcut : p ≤ c * K ^ 2)
    (hdc : ContinuousOn d (Icc K T)) (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (hratio : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s / d x ≤ A * Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)))
    (hjet : ∀ x ∈ Icc K T, |dp x| ≤ B * (1 + x) * d x)
    (dJ ellJ : Jet K T)
    (hdJ : ∀ x : Icc K T, value dJ x = d x ∧ velocity dJ x = dp x)
    (hellJ : ∀ x : Icc K T, value ellJ x = companion d K x ∧
      velocity ellJ x = companionJet d dp K x)
    (F : C(Icc K T, ℝ)) :
    let C := A ^ 3 / (2 * c) + B * A ^ 3 / (2 * c) + (B * A ^ 2 / (2 * c) + 1) * A
    IntervalGaussian.jetNorm (by linarith only [hK]) c p
      (mixedIntegralOperator hKT dJ ellJ F) ≤
      (8 * C / (c * K)) * IntervalGaussian.sourceNorm (by linarith only [hK]) c p F := by
  obtain ⟨hC, hv, _hl, _hr, hj, _hjump⟩ :=
    ScalarMixedKernelGaussianEstimate.gaussian_envelopes hK hc hA hB hdc hpos hratio hjet
  refine mixedIntegralOperator_gaussian_jetNorm_le hKT hK hc hp hpcut hC dJ ellJ ?_ ?_ F
  · intro x hx s hs
    simpa only [ScalarMixedKernelIntegral.kernel, IccExtend_of_mem hKT.le (value dJ) hx,
      IccExtend_of_mem hKT.le (value dJ) hs, IccExtend_of_mem hKT.le (value ellJ) hx,
      IccExtend_of_mem hKT.le (value ellJ) hs, (hdJ ⟨x, hx⟩).1, (hdJ ⟨s, hs⟩).1,
      (hellJ ⟨x, hx⟩).1, (hellJ ⟨s, hs⟩).1, neg_mul] using hv x hx s hs
  · intro x hx s hs
    simpa only [ScalarMixedKernelIntegral.jetKernel, IccExtend_of_mem hKT.le (value dJ) hs,
      IccExtend_of_mem hKT.le (velocity dJ) hx, IccExtend_of_mem hKT.le (value ellJ) hs,
      IccExtend_of_mem hKT.le (velocity ellJ) hx, (hdJ ⟨s, hs⟩).1, (hdJ ⟨x, hx⟩).2,
      (hellJ ⟨s, hs⟩).1, (hellJ ⟨x, hx⟩).2, neg_mul] using hj x hx s hs

/-- The estimate transfers to any inverse with the exact literal value formula. -/
theorem of_literal_formula {K T A B c p : ℝ} {V d dp : ℝ → ℝ}
    (hKT : K < T) (hK : 1 ≤ K) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : 0 ≤ p) (hpcut : p ≤ c * K ^ 2)
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x * d x) (Icc K T) x)
    (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (hratio : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s / d x ≤ A * Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)))
    (hjet : ∀ x ∈ Icc K T, |dp x| ≤ B * (1 + x) * d x)
    (S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x)
    (F : C(Icc K T, ℝ)) :
    let C := A ^ 3 / (2 * c) + B * A ^ 3 / (2 * c) + (B * A ^ 2 / (2 * c) + 1) * A
    IntervalGaussian.jetNorm (by linarith only [hK]) c p (S F) ≤
      (8 * C / (c * K)) * IntervalGaussian.sourceNorm (by linarith only [hK]) c p F := by
  have hne : ∀ x ∈ Icc K T, d x ≠ 0 := fun x hx => (hpos x hx).ne'
  rw [ContinuousIntervalMixedInverse.eq_mixedIntegralOperator_of_values hKT
    (fun x hx => (hd x hx).continuousWithinAt) (fun x hx => (hdp x hx).continuousWithinAt)
    (continuousOn_companion hd hne) (continuousOn_companionJet hd hdp hne)
    hd (fun _x hx => hasDerivWithinAt_companion hd hne hx) S hS]
  exact of_frame hKT hK hc hA hB hp hpcut (fun x hx => (hd x hx).continuousWithinAt)
    hpos hratio hjet _ _ (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) F

/-- A smaller Gaussian rate weakens the ordered-pair ratio envelope. -/
theorem exp_rate_mono {a b x y : ℝ} (hba : b ≤ a) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-a * (y ^ 2 - x ^ 2)) ≤ Real.exp (-b * (y ^ 2 - x ^ 2)) := by
  have hgap : 0 ≤ y ^ 2 - x ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hx (hx.trans hxy)).mpr hxy)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hba) hgap)

/-- A fourfold Gaussian ratio gives the baseline estimate with a K-independent constant. -/
theorem of_literal_formula_strong_ratio {K T B c p : ℝ} {V d dp : ℝ → ℝ}
    (hKT : K < T) (hK : 1 ≤ K) (hc : 0 < c) (hB : 0 ≤ B)
    (hp : 0 ≤ p) (hpcut : p ≤ c * K ^ 2)
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x * d x) (Icc K T) x)
    (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (hratio : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s / d x ≤ Real.exp (-(4 * c) * (s ^ 2 - x ^ 2)))
    (hjet : ∀ x ∈ Icc K T, |dp x| ≤ B * (1 + x) * d x)
    (S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x)
    (F : C(Icc K T, ℝ)) :
    let C := 8 * (1 / (2 * c) + B / (2 * c) + (B / (2 * c) + 1)) / c
    IntervalGaussian.jetNorm (by linarith only [hK]) c p (S F) ≤
      (C / K) * IntervalGaussian.sourceNorm (by linarith only [hK]) c p F := by
  have hr : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s / d x ≤ 1 * Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)) :=
    fun x hx s hs hxs => (hratio x hx s hs hxs).trans
      (by simpa only [one_mul] using (exp_rate_mono (by linarith only [hc] : 2 * c ≤ 4 * c)
        ((zero_le_one.trans hK).trans hx.1) hxs))
  simpa only [one_pow, one_mul, mul_one, div_mul_eq_div_div] using
    (of_literal_formula hKT hK hc zero_le_one hB hp hpcut hd hdp hpos hr hjet S hS F)

end GiantVortex.ScalarMixedGaussianWeightedBound
end
