module

public import GiantVortex.HalfLineReweightingLinearMap
public import GiantVortex.HalfLineGaussianWeightPositivity
public import GiantVortex.GaussianWeightExponentScaling

/-! Canonical inclusion into the weaker polynomial Gaussian space. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineGaussian

theorem existsUnique_exponent_inclusion {K p q : ℝ} (ha : -1 < K)
    (c : ℝ) (hpq : p ≤ q) :
    ∃! I : HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p) →ₗ[ℝ]
      HalfLineC1.Jet K (weight ha c q) (derivativeWeight ha c q),
      (∀ z x, HalfLineC1.value (I z) x = HalfLineC1.value z x ∧
        HalfLineC1.velocity (I z) x = HalfLineC1.velocity z x) ∧
      (∀ z, ‖I z‖ ≤ (1+K)^(p-q)*‖z‖) :=
  HalfLineC1.existsUnique_reweighting (weight_pos ha c p) (derivativeWeight_pos ha c p)
    (weight_pos ha c q) (derivativeWeight_pos ha c q)
    (Real.rpow_nonneg (by linarith only [ha]) _)
    (fun x => gaussian_weight_le_scaled ha x.property hpq)
    (fun x => (mul_le_mul_of_nonneg_left
      (gaussian_weight_le_scaled (c := c) ha x.property hpq)
      (show 0 ≤ 1+(x:ℝ) by linarith only [ha, show K ≤ (x:ℝ) from x.property])).trans_eq (mul_left_comm _ _ _))

theorem pair_ball_of_exponent_inclusion {K p q ε : ℝ} (ha : -1 < K) (c : ℝ)
    (I : HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p) →ₗ[ℝ]
      HalfLineC1.Jet K (weight ha c q) (derivativeWeight ha c q))
    (hI : ∀ z, ‖I z‖ ≤ (1+K)^(p-q)*‖z‖)
    (φ h : HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p))
    (hball : ‖φ‖+‖h‖ ≤ ε*(1+K)^(-p)) :
    ‖I φ‖+‖I h‖ ≤ ε*(1+K)^(-q) :=
  (add_le_add (hI φ) (hI h)).trans
    (((mul_add _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hball
      (Real.rpow_nonneg (by linarith only [ha]) _))).trans_eq (gaussian_radius_scaling ha))

end GiantVortex.HalfLineGaussian
end
