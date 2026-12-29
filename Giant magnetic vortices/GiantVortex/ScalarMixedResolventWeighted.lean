module

public import GiantVortex.GaussianIntervalWeightComparison
public import GiantVortex.IntervalWeightedNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Cubic coefficient multiplication between the manuscript's literal Gaussian norms. -/

noncomputable section
public section
open Set
namespace GiantVortex.ScalarMixedResolventWeighted
open IntervalC1

/-- Two extra polynomial powers absorb the cubic potential difference in the source weight. -/
theorem cubic_weight_le {K T c p q : ℝ} (ha : -1 < K) (hK : 0 ≤ K)
    (hpq : p + 2 ≤ q) (x : Icc K T) :
    (1 + (x : ℝ)) ^ 3 * IntervalGaussian.weight ha c p x ≤
      IntervalGaussian.derivativeWeight ha c q x := by
  have hx : 0 < 1 + (x : ℝ) := by linarith only [ha, x.property.1]
  have hbase : 1 ≤ 1 + (x : ℝ) := le_add_of_nonneg_right (hK.trans x.property.1)
  have hh := Real.rpow_le_rpow_of_exponent_le hbase (show p + 3 ≤ q + 1 by linarith only [hpq])
  have hpId : (1 + (x : ℝ)) ^ 3 * (1 + (x : ℝ)) ^ p = (1 + (x : ℝ)) ^ (p + 3) := by
    rw [Real.rpow_add hx]
    rw [Real.rpow_ofNat]
    ring
  have hqId : (1 + (x : ℝ)) * (1 + (x : ℝ)) ^ q = (1 + (x : ℝ)) ^ (q + 1) := by
    rw [Real.rpow_add_one hx.ne']
    ring
  change (1 + (x : ℝ)) ^ 3 * ((1 + (x : ℝ)) ^ p * Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2))) ≤ (1 + (x : ℝ)) * ((1 + (x : ℝ)) ^ q * Real.exp (-c * ((x : ℝ) ^ 2 - K ^ 2)))
  rw [← mul_assoc, hpId, ← mul_assoc, hqId]
  exact mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)

/-- The value summand is controlled by the literal sum norm. -/
theorem value_le_jetNorm_weight {K T : ℝ} (ha : -1 < K) (c p : ℝ)
    (z : Jet K T) (x : Icc K T) :
    |value z x| ≤ IntervalGaussian.jetNorm ha c p z * IntervalGaussian.weight ha c p x := by
  exact (abs_le_sourceNorm_mul (IntervalGaussian.weight ha c p)
    (IntervalGaussian.weight_pos ha c p) (value z) x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (sourceNorm_nonneg (IntervalGaussian.derivativeWeight ha c p) _ (velocity z)))
        (IntervalGaussian.weight_pos ha c p x).le)

/-- Multiplication by a cubic coefficient maps X_p into C Y_q when q >= p+2. -/
theorem coefficient_mul_sourceNorm_le {K T c p q C : ℝ}
    (ha : -1 < K) (hK : 0 ≤ K) (hpq : p + 2 ≤ q) (hC : 0 ≤ C)
    (Q : C(Icc K T, ℝ)) (hQ : ∀ x : Icc K T, |Q x| ≤ C * (1 + (x : ℝ)) ^ 3)
    (z : Jet K T) :
    IntervalGaussian.sourceNorm ha c q (Q * value z) ≤ C * IntervalGaussian.jetNorm ha c p z := by
  have hN : 0 ≤ IntervalGaussian.jetNorm ha c p z :=
    jetNorm_nonneg (IntervalGaussian.weight ha c p) (IntervalGaussian.derivativeWeight ha c p) _ _ z
  apply sourceNorm_le (IntervalGaussian.derivativeWeight ha c q) (IntervalGaussian.derivativeWeight_pos ha c q) (Q * value z) (mul_nonneg hC hN)
  intro x
  change |Q x * value z x| ≤ (C * IntervalGaussian.jetNorm ha c p z) * IntervalGaussian.derivativeWeight ha c q x
  have hbase : 0 ≤ 1 + (x : ℝ) := add_nonneg zero_le_one (hK.trans x.property.1)
  have hh := mul_le_mul (hQ x) (value_le_jetNorm_weight ha c p z x) (abs_nonneg (value z x)) (mul_nonneg hC (pow_nonneg hbase 3))
  rw [abs_mul]
  calc
    _ ≤ (C * (1 + (x : ℝ)) ^ 3) *
        (IntervalGaussian.jetNorm ha c p z * IntervalGaussian.weight ha c p x) := hh
    _ = (C * IntervalGaussian.jetNorm ha c p z) *
        ((1 + (x : ℝ)) ^ 3 * IntervalGaussian.weight ha c p x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cubic_weight_le ha hK hpq x) (mul_nonneg hC hN)

/-- The resolvent identity and the two inverse estimates give the weighted comparison. -/
theorem resolvent_jetNorm_le {K T c p q LS LA CQ : ℝ}
    (ha : -1 < K) (hK : 0 ≤ K) (hpq : p + 2 ≤ q) (hLS : 0 ≤ LS) (hCQ : 0 ≤ CQ)
    (S A : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (Q : C(Icc K T, ℝ)) (hQ : ∀ x : Icc K T, |Q x| ≤ CQ * (1 + (x : ℝ)) ^ 3)
    (hdiff : ∀ F : C(Icc K T, ℝ), S F - A F = S (Q * value (A F)))
    (hS : ∀ F : C(Icc K T, ℝ), IntervalGaussian.jetNorm ha c q (S F) ≤
      LS * IntervalGaussian.sourceNorm ha c q F)
    (hA : ∀ F : C(Icc K T, ℝ), IntervalGaussian.jetNorm ha c p (A F) ≤
      LA * IntervalGaussian.sourceNorm ha c p F)
    (F : C(Icc K T, ℝ)) :
    IntervalGaussian.jetNorm ha c q (S F - A F) ≤
      LS * CQ * LA * IntervalGaussian.sourceNorm ha c p F := by
  rw [hdiff F]
  have hmul := coefficient_mul_sourceNorm_le (c := c) ha hK hpq hCQ Q hQ (A F)
  have hfirst := (hS (Q * value (A F))).trans (mul_le_mul_of_nonneg_left hmul hLS)
  have hsecond := mul_le_mul_of_nonneg_left (hA F) (mul_nonneg hLS hCQ)
  calc
    _ ≤ LS * (CQ * IntervalGaussian.jetNorm ha c p (A F)) := hfirst
    _ = (LS * CQ) * IntervalGaussian.jetNorm ha c p (A F) := by ring
    _ ≤ (LS * CQ) * (LA * IntervalGaussian.sourceNorm ha c p F) := hsecond
    _ = _ := by ring

end GiantVortex.ScalarMixedResolventWeighted
end
