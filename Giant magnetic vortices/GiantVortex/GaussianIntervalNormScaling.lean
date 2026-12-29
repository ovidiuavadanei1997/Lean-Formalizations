module

public import GiantVortex.GaussianIntervalWeight
public import GiantVortex.IntervalWeightedNormScaling
public import GiantVortex.GaussianWeightExponentScaling

/-! Polynomial comparison with the exact factor required by the original nonlinear ball. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalGaussian

theorem jetNorm_le_scaled_exponent {K T p q : ℝ} (ha : -1 < K)
    (c : ℝ) (hpq : p ≤ q) (z : IntervalC1.Jet K T) :
    jetNorm ha c q z ≤ (1+K)^(p-q)*jetNorm ha c p z :=
  IntervalC1.jetNorm_le_scaled (weight ha c p) (derivativeWeight ha c p)
    (weight ha c q) (derivativeWeight ha c q) (weight_pos ha c p)
    (derivativeWeight_pos ha c p) (weight_pos ha c q) (derivativeWeight_pos ha c q)
    (Real.rpow_nonneg (by linarith only [ha]) _)
    (fun x => gaussian_weight_le_scaled ha x.property.1 hpq)
    (fun x => (mul_le_mul_of_nonneg_left
      (gaussian_weight_le_scaled (c := c) ha x.property.1 hpq)
      (show 0 ≤ 1+(x:ℝ) by linarith only [ha, x.property.1])).trans_eq
        (mul_left_comm _ _ _)) z

theorem pair_ball_mono_exponent {K T p q ε : ℝ} (ha : -1 < K)
    (c : ℝ) (hpq : p ≤ q) (φ h : IntervalC1.Jet K T)
    (hball : jetNorm ha c p φ+jetNorm ha c p h ≤ ε*(1+K)^(-p)) :
    jetNorm ha c q φ+jetNorm ha c q h ≤ ε*(1+K)^(-q) :=
  (add_le_add (jetNorm_le_scaled_exponent ha c hpq φ)
    (jetNorm_le_scaled_exponent ha c hpq h)).trans
      (((mul_add _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hball
        (Real.rpow_nonneg (by linarith only [ha]) _))).trans_eq (gaussian_radius_scaling ha))

end GiantVortex.IntervalGaussian
end
