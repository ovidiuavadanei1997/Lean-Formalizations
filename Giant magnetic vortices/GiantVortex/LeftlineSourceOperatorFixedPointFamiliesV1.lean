module

public import GiantVortex.LeftlineCoupledOperatorsFromDataV1
public import GiantVortex.LeftlineCoupledFixedPointFamilyV1

/-! Actual integral operators and their true unique normalized fixed-point
family from natural common-ray data. No operator or fixed point is an input. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.SourceCoupledOperatorFixedPoint

open WeberActualModelKernel LeftlineDampedScalarRowV1 DampedMagneticGreen

theorem exists_actual_operator_fixedPoint_families
    {A : Type*} [MetricSpace A] [CompactSpace A]
    {Y C Q δ L U B : ℝ} (hY : 1 ≤ Y) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hδ : 0 < δ) (hL : 0 < L) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (D q h0 p σ : A → C(Iic (-Y), ℝ)) (k : A → ℝ)
    (hDjoint : Continuous (fun z : A × Iic (-Y) => D z.1 z.2))
    (hqjoint : Continuous (fun z : A × Iic (-Y) => q z.1 z.2))
    (hh0joint : Continuous (fun z : A × Iic (-Y) => h0 z.1 z.2))
    (hpjoint : Continuous (fun z : A × Iic (-Y) => p z.1 z.2))
    (hσjoint : Continuous (fun z : A × Iic (-Y) => σ z.1 z.2))
    (hDpos : ∀ a z, 0 < D a z) (hp : ∀ a z, 0 < p a z)
    (hh0pos : ∀ a z, 0 ≤ h0 a z)
    (hkpos : ∀ a, 0 < k a) (hkupper : ∀ a, k a ≤ 2)
    (hK : ∀ a x t, x ≤ -Y → t ≤ -Y → kernel (D a) x t ≤ C)
    (hqGaussian : ∀ a (s : Ici Y), |clamp (q a) (-(s : ℝ))| ≤
      Q * exp (-(2 * δ) * (s : ℝ) ^ 2))
    (hh0upper : ∀ a (s : Ici Y), clamp (h0 a) (-(s : ℝ)) ≤
      U * (s : ℝ) ^ (k a) * exp (-(k a) * (s : ℝ) ^ 2))
    (hplower : ∀ a (r : Ici Y), L * (r : ℝ) ^ (k a - 2) *
      exp (-(k a) * (r : ℝ) ^ 2) ≤ clamp (p a) (-(r : ℝ)))
    (hσGaussian : ∀ a (r : Ici Y),
      |clamp (σ a) (-(r : ℝ)) * exp (δ * (r : ℝ) ^ 2)| ≤ B * exp (-δ * (r : ℝ) ^ 2))
    (hScalarMass : C * Q * PrivateGaussianMoments.zeroth 0 δ Y ≤ (1 / 4 : ℝ))
    (hMagneticMass : (U / L) * PrivateGaussianMoments.zeroth 3 δ Y ≤ (1 / 4 : ℝ))
    (hMultiplierTail : B * exp (-δ * Y ^ 2) ≤ (1 / 4 : ℝ)) :
    ∃ S H M : A → (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ),
      Continuous S ∧ Continuous H ∧ Continuous M ∧
      (∀ a, ‖S a‖ ≤ (1 / 4 : ℝ) ∧ ‖H a‖ ≤ (1 / 4 : ℝ) ∧ ‖M a‖ ≤ (1 / 4 : ℝ)) ∧
      (∀ a (F : Ici Y →ᵇ ℝ) (r : Ici Y),
        S a F r = (∫ t : ℝ in Ici 0, dampedScalarRow (D a) (q a) δ r (projIci 0 t) *
          F (projIci Y (Y + t))) ∧
        H a F r = (∫ t : ℝ in Ici 0, dampedMagneticRow hY (h0 a) (p a) (hp a) δ r (projIci 0 t) *
          F (projIci Y (Y + t))) ∧
        M a F r = (clamp (σ a) (-(r : ℝ)) * exp (δ * (r : ℝ) ^ 2)) * F r) ∧
      (∀ a (F : Ici Y →ᵇ ℝ),
        Tendsto (fun r : ℝ => H a F (projIci Y r)) atTop (𝓝 (0 : ℝ))) ∧
      ∃! u : A → (Ici Y →ᵇ ℝ), Continuous u ∧
        (∀ a, u a = 1 + H a ((S a + M a) (u a))) ∧
        (∀ a, ‖u a‖ ≤ (4 / 3 : ℝ) ∧ ‖u a - 1‖ ≤ (1 / 3 : ℝ) ∧
          ∀ y : Ici Y, (2 / 3 : ℝ) ≤ u a y ∧ u a y ≤ (4 / 3 : ℝ)) ∧
        (∀ a, Tendsto (fun r : ℝ => u a (projIci Y r)) atTop (𝓝 (1 : ℝ))) ∧
        (∀ a (b : ℝ) (F : Ici Y →ᵇ ℝ),
          F = b • (1 : Ici Y →ᵇ ℝ) + H a ((S a + M a) F) → F = b • u a) := by
  obtain ⟨S, H, M, hS, hH, hM, hnorm, hforms, hHzero⟩ :=
    LeftlineCoupledOperatorsFromDataV1.exists_actual_coupled_operator_families
      hY hC hQ hδ hL hU hB D q h0 p σ k
      hDjoint hqjoint hh0joint hpjoint hσjoint hDpos hp hh0pos hkpos hkupper
      hK hqGaussian hh0upper hplower hσGaussian hScalarMass hMagneticMass hMultiplierTail
  refine ⟨S, H, M, hS, hH, hM, hnorm, hforms, hHzero, ?_⟩
  exact LeftlineCoupledFixedPointFamilyV1.existsUnique_continuous_coupled_fixedPoint_family
    H S M hH hS hM (fun a => (hnorm a).2.1) (fun a => (hnorm a).1)
    (fun a => (hnorm a).2.2) hHzero

end GiantVortex.SourceCoupledOperatorFixedPoint

end
