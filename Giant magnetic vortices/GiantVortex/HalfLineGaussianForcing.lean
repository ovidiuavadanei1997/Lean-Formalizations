module

public import GiantVortex.HalfLineWeightedJetBasic
public import GiantVortex.HalfLineGaussianWeightPositivity

/-! Passing between intrinsic continuous forcing and its clamped representative. -/

public section
open Set
namespace GiantVortex.HalfLineGaussian

theorem forcing_bound_extend {K c p A : ℝ} (ha : -1 < K)
    (F : C(Ici K, ℝ)) (hF : ∀ x, |F x| ≤ A * derivativeWeight ha c p x) :
    ∀ s ∈ Ici K, |HalfLineC1.extend F s| ≤
      A * ((1+s)^(p+1)*Real.exp (-c*(s^2-K^2))) := by
  intro s hs
  simpa only [HalfLineC1.extend_coe F ⟨s, hs⟩, derivativeWeight, weight, ContinuousMap.coe_mk,
    Real.rpow_add_one (show 1+s ≠ 0 by linarith only [ha, show K ≤ s from hs]), mul_comm, mul_left_comm, mul_assoc] using hF ⟨s, hs⟩

end GiantVortex.HalfLineGaussian
end
