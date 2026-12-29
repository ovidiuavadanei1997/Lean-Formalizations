module

public import GiantVortex.GaussianIntervalWeight
public import GiantVortex.IntervalWeightedNorm
import GiantVortex.HalfLineGaussianEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absolute Gaussian bounds give a small literal interval jet norm,
with the cutoff and polynomial factors retained. -/

public section
open Set
namespace GiantVortex.IntervalGaussian

theorem exp_le_normalized_weight {K T c d p : ℝ} (ha : -1 < K)
    (hK : 0 ≤ K) (hcd : c ≤ d) (hp : 0 ≤ p) (x : Icc K T) :
    Real.exp (-d * (x : ℝ) ^ 2) ≤
      (Real.exp (-d * K ^ 2) * (1 + K) ^ (-p)) * weight ha c p x :=
  HalfLineGaussian.exp_le_normalized_weight hK hcd hp ⟨x, x.property.1⟩

theorem jetNorm_le_of_gaussian_envelope {K T c d p A : ℝ} (ha : -1 < K)
    (hK : 0 ≤ K) (hcd : c ≤ d) (hp : 0 ≤ p) (hA : 0 ≤ A)
    (z : IntervalC1.Jet K T)
    (hv : ∀ x : Icc K T, |IntervalC1.value z x| ≤ A * Real.exp (-d * (x : ℝ) ^ 2))
    (hd : ∀ x : Icc K T, |IntervalC1.velocity z x| ≤
      (1 + (x : ℝ)) * (A * Real.exp (-d * (x : ℝ) ^ 2))) :
    jetNorm ha c p z ≤ (2 * A * Real.exp (-d * K ^ 2)) * (1 + K) ^ (-p) := by
  let B := (A * Real.exp (-d * K ^ 2)) * (1 + K) ^ (-p)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hA (Real.exp_pos _).le)
    (Real.rpow_nonneg (by linarith only [hK]) _)
  have he (x : Icc K T) : A * Real.exp (-d * (x : ℝ) ^ 2) ≤ B * weight ha c p x :=
    (mul_le_mul_of_nonneg_left (exp_le_normalized_weight ha hK hcd hp x) hA).trans_eq
      (by dsimp only [B]; ring)
  refine (IntervalC1.jetNorm_le _ _ (weight_pos ha c p) (derivativeWeight_pos ha c p)
    z hB hB (fun x => (hv x).trans (he x)) ?_).trans_eq (by dsimp only [B]; ring)
  exact fun x => (hd x).trans ((mul_le_mul_of_nonneg_left (he x)
    (add_nonneg zero_le_one (hK.trans x.property.1))).trans_eq
      (by change (1 + (x : ℝ)) * (B * weight ha c p x) =
            B * ((1 + (x : ℝ)) * weight ha c p x)
          ring))

end GiantVortex.IntervalGaussian
end
