module

public import GiantVortex.HalfLineGaussianDecay
public import GiantVortex.HalfLineGaussianWeightPositivity
public import GiantVortex.HalfLineWeightedJetNorm
public import GiantVortex.HalfLineRepresentativeLimits

/-! Both physical coordinates of a polynomial Gaussian jet vanish at infinity. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.HalfLineGaussian

theorem jet_limits {K c p : ℝ} (ha : -1 < K) (hc : 0 < c) (hp : 0 ≤ p)
    (z : HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p)) :
    Tendsto (HalfLineC1.value z) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
    Tendsto (HalfLineC1.velocity z) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) := by
  constructor
  · apply (HalfLineC1.tendsto_representative_iff (HalfLineC1.extend_coe (HalfLineC1.value z))).mp
    apply tendsto_zero_of_bound hc hp (A := ‖z‖)
    intro x hx
    rw [HalfLineC1.extend_coe _ ⟨x,hx⟩]
    have hb := HalfLineC1.norm_value_le z ⟨x,hx⟩
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (weight_pos ha c p ⟨x,hx⟩)] at hb
    exact hb.trans_eq (mul_comm _ _)
  · apply (HalfLineC1.tendsto_representative_iff (HalfLineC1.extend_coe (HalfLineC1.velocity z))).mp
    apply tendsto_zero_of_bound hc (show 0 ≤ p+1 by linarith only [hp]) (A := ‖z‖)
    intro x hx
    rw [HalfLineC1.extend_coe _ ⟨x,hx⟩]
    have hb := HalfLineC1.norm_velocity_le z ⟨x,hx⟩
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (derivativeWeight_pos ha c p ⟨x,hx⟩)] at hb
    have he : derivativeWeight ha c p ⟨x,hx⟩ =
        (1+x)^(p+1)*Real.exp (-c*(x^2-K^2)) := by
      rw [Real.rpow_add (by linarith only [ha,show K ≤ x from hx] : 0 < 1+x),Real.rpow_one]
      change (1+x)*((1+x)^p*Real.exp (-c*(x^2-K^2))) = _
      ring
    simpa only [he,mul_comm] using hb

end GiantVortex.HalfLineGaussian
end
