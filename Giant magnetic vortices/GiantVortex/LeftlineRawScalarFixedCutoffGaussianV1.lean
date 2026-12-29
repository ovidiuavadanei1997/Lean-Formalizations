module

public import GiantVortex.LeftlineScalarForcingGaussianV1
public import GiantVortex.LeftlineRawScalarRecoveryV1
public import GiantVortex.PrivateWeberRawUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Raw scalar affine recovery after PRODUCED magnetic BCF membership. The
actual psi=p*u identity is a transparent prior producer boundary. No scalar
weighted membership, outer L1, flux trace or normalized derivative is assumed.
The raw scalar amplitude is an unrestricted finite real, including zero. -/

public section

open Set Real Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineRawScalarFixedCutoffRecoveryV1

open WeberActualModelKernel PrivateGaussianMoments

/-- At the PROVIDED common cutoff, the two explicit numeric moment cuts
produce scalar forcing/outer L1 and raw affine recovery. No selected extra
cutoff is introduced, and the amplitude is every finite real, including zero. -/
theorem raw_scalar_gaussian_recovery_at_numeric_cutoff
    {alo ahi klo khi a k Y L B A : ℝ} (hklo : 0 < klo) (hY : 1 ≤ Y)
    (hcut1 : (max |4 * alo| |4 * ahi| + 2) / (2 * klo) ≤ Y ^ 2)
    (hcut2 : (max |2 * alo - 1| |2 * ahi - 1| + 2) / klo ≤ Y ^ 2)
    (ha : a ∈ Icc alo ahi) (hk : k ∈ Icc klo khi) (hL : 0 < L) (hB : 0 ≤ B)
    (D Dp pot coup p ψ ξ ξp : C(Iic (-Y), ℝ)) (u : Iic (-Y) →ᵇ ℝ)
    (hDjets : ∀ y : Iic (-Y),
      HasDerivWithinAt (clamp D) (Dp y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp Dp) (pot y * D y) (Iic (-Y)) y.val)
    (hDzero : Tendsto (clamp D) atBot (𝓝 0))
    (hξjets : ∀ y : Iic (-Y),
      HasDerivWithinAt (clamp ξ) (ξp y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp ξp) (pot y * ξ y + coup y * ψ y) (Iic (-Y)) y.val)
    (hquot : Tendsto (fun y : Iic (-Y) => ξ y / D y)
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 A))
    (hψ : ∀ y : Iic (-Y), ψ y = p y * u y)
    (hLower : ∀ y : Iic (-Y), L * density a (k / 2) (-y.val) ≤ D y)
    (hEnvelope : ∀ y : Iic (-Y), |D y * coup y * p y| ≤ B * density (4 * a) (2 * k) (-y.val)) :
    let f := fun t : ℝ => clamp coup t * clamp ψ t
    let J := fun y : ℝ => ∫ s : ℝ in Iic y, (clamp D s ^ 2)⁻¹ *
      ∫ t : ℝ in Iic s, clamp D t * f t
    IntegrableOn (fun t : ℝ => clamp D t * f t) (Iic (-Y)) ∧
      IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ *
        ∫ t : ℝ in Iic s, clamp D t * f t) (Iic (-Y)) ∧
      Tendsto J atBot (𝓝 0) ∧ ∀ y : Iic (-Y),
        ξ y / D y = A + J y.val ∧ ξ y = A * D y + D y * J y.val ∧
        |J y.val| ≤ ((L ^ 2)⁻¹ * ((B * ‖u‖) / (2 * klo ^ 2))) *
          density (2 * a - 2) k (-y.val) ∧
        HasDerivWithinAt J ((clamp D y.val ^ 2)⁻¹ *
          ∫ t : ℝ in Iic y.val, clamp D t * f t) (Iic (-Y)) y.val := by
  let f : ℝ → ℝ := fun t => clamp coup t * clamp ψ t
  let J : ℝ → ℝ := fun y => ∫ s : ℝ in Iic y, (clamp D s ^ 2)⁻¹ *
    ∫ t : ℝ in Iic s, clamp D t * f t
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hf : Continuous f := (clamp_continuous coup).mul (clamp_continuous ψ)
  have hLowerR : ∀ t ∈ Iic (-Y), L * density a (k / 2) (-t) ≤ clamp D t := by
    intro t ht
    rw [clamp_apply D ht]
    exact hLower ⟨t, ht⟩
  have hDpos : ∀ t ∈ Iic (-Y), 0 < clamp D t := by
    intro t ht
    have htY : t ≤ -Y := ht
    have ht0 : 0 < -t := by linarith only [htY, hYpos]
    exact (mul_pos hL (density_pos a (k / 2) ht0)).trans_le (hLowerR t ht)
  have hForce : ∀ t ∈ Iic (-Y),
      |clamp D t * f t| ≤ (B * ‖u‖) * density (4 * a) (2 * k) (-t) := by
    intro t ht
    have htY : t ≤ -Y := ht
    have ht0 : 0 < -t := by linarith only [htY, hYpos]
    have hnum := hEnvelope ⟨t, ht⟩
    have hunorm : |u ⟨t, ht⟩| ≤ ‖u‖ := by
      simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm ⟨t, ht⟩
    dsimp only [f]
    rw [clamp_apply D ht, clamp_apply coup ht, clamp_apply ψ ht, hψ ⟨t, ht⟩]
    have halg : D ⟨t, ht⟩ * (coup ⟨t, ht⟩ * (p ⟨t, ht⟩ * u ⟨t, ht⟩)) =
        (D ⟨t, ht⟩ * coup ⟨t, ht⟩ * p ⟨t, ht⟩) * u ⟨t, ht⟩ := by ring
    rw [halg, abs_mul]
    calc
      |D ⟨t, ht⟩ * coup ⟨t, ht⟩ * p ⟨t, ht⟩| * |u ⟨t, ht⟩| ≤
          (B * density (4 * a) (2 * k) (-t)) * ‖u‖ :=
        mul_le_mul hnum hunorm (abs_nonneg _) (mul_nonneg hB (density_pos _ _ ht0).le)
      _ = _ := by ring
  have hG := LeftlineScalarForcingGaussianV1.scalar_forcing_outer_bounds
    hklo hY hcut1 hcut2 ha hk le_rfl hL (mul_nonneg hB (norm_nonneg u))
    (clamp D) f (clamp_continuous D).continuousOn hf.continuousOn hLowerR hForce
  have hquot' : Tendsto (fun y : Iic (-Y) => ξ y / clamp D y.val)
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 A) := by
    apply hquot.congr
    intro y
    rw [clamp_apply D y.property]
  have hquotR : Tendsto (fun t : ℝ => clamp ξ t / clamp D t) atBot (𝓝 A) :=
    PrivateWeberRawUniqueness.normalization_to_ambient ξ (clamp D) hquot'
  have hcDf : ContinuousOn (fun t : ℝ => clamp D t * f t) (Iic (-Y)) := by
    apply ((clamp_continuous D).mul hf).continuousOn.congr
    intro t ht
    simp only [Pi.mul_apply]
  have hRecovery := LeftlineRawScalarRecoveryV1.raw_forced_scalar_affine_recovery
    (clamp pot) f (clamp ξ) (clamp ξp) (clamp D) (clamp Dp)
    (fun t ht => by rw [clamp_apply ξp ht]; exact (hξjets ⟨t, ht⟩).1)
    (fun t ht => by
      have hd := (hξjets ⟨t, ht⟩).2
      apply hd.congr_deriv
      dsimp only [f]
      rw [clamp_apply pot ht, clamp_apply ξ ht, clamp_apply coup ht, clamp_apply ψ ht])
    (fun t ht => by rw [clamp_apply Dp ht]; exact (hDjets ⟨t, ht⟩).1)
    (fun t ht => by rw [clamp_apply pot ht, clamp_apply D ht]; exact (hDjets ⟨t, ht⟩).2)
    hDpos hDzero hquotR hG.1 hcDf hG.2.1
  refine ⟨hG.1, hG.2.1, hRecovery.2, ?_⟩
  intro y
  have hr := hRecovery.1 y.val y.property
  have hg := hG.2.2 y.val y.property
  refine ⟨?_, ?_, hg.2.2.1, hg.2.2.2⟩
  · simpa only [clamp_apply ξ y.property, clamp_apply D y.property] using hr.1
  · simpa only [clamp_apply ξ y.property, clamp_apply D y.property] using hr.2

end GiantVortex.LeftlineRawScalarFixedCutoffRecoveryV1

end
