module

public import GiantVortex.UniformNoncompactWeberInverse
public import GiantVortex.InterfaceParameterWindow

/-! The noncompact inverse on the exact compact parameter carrier of the manuscript. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex
open ScalarHalfLine ScalarReductionOfOrder

theorem exists_compact_noncompact_weber_inverse
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) {p : ℝ} (hp : 0 ≤ p) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ c L : ℝ, 0 < c ∧ 0 < L ∧
      ∀ K : ℝ, K₀ ≤ K → ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
      ∃ d dp : ℝ → ℝ, d K = 1 ∧ (∀ x ∈ Ici K, 0 < d x) ∧
        (∀ x ∈ Ici K, HasDerivAt d (dp x) x ∧
          HasDerivAt dp (((β : ℝ) * x ^ 2 - (β : ℝ)) * d x) x) ∧
        Tendsto d atTop (𝓝 0) ∧
        ∀ F : ℝ → ℝ, ContinuousOn F (Ici K) → ∀ A : ℝ, 0 ≤ A →
          (∀ s ∈ Ici K,
            |F s| ≤ A * ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2)))) →
          let u := response d (companion d K) F K
          let v := responseJet d dp (companion d K) (companionJet d dp K) F K
          ∃ ha : -1 < K, ∃ z : HalfLineC1.Jet K (HalfLineGaussian.weight ha c p)
              (HalfLineGaussian.derivativeWeight ha c p),
            IntegrableOn (fun s => d s * F s) (Ici K) ∧
            (∀ x : Ici K, HalfLineC1.value z x = u x ∧ HalfLineC1.velocity z x = v x) ∧
            ‖z‖ ≤ (L / K) * A ∧ u K = 0 ∧
            (∀ x ∈ Ici K, HasDerivWithinAt u (v x) (Ici K) x ∧
              HasDerivWithinAt v (((β : ℝ) * x ^ 2 - (β : ℝ)) * u x + F x) (Ici K) x) ∧
            Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
            (∀ U Up : ℝ → ℝ, U K = 0 → Tendsto U atTop (𝓝 0) →
              (∀ x ∈ Ici K, HasDerivWithinAt U (Up x) (Ici K) x ∧
                HasDerivWithinAt Up (((β : ℝ) * x ^ 2 - (β : ℝ)) * U x + F x) (Ici K) x) →
              ∀ x ∈ Ici K, U x = u x ∧ Up x = v x) := by
  obtain ⟨b, _, hb, _, _, hβbound⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  obtain ⟨K₀, hK₀, c, L, hc, hL, hall⟩ := exists_uniform_noncompact_weber_inverse
    (Real.sqrt_pos.mpr hb) hp
  refine ⟨K₀, hK₀, c, L, hc, hL, fun K hK β hβ => ?_⟩
  have hν2 : Real.sqrt (β : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,
    by simpa only [show (2 : ℝ) ^ 2 = 4 from by norm_num] using β.property.2.le⟩
  simpa only [Real.sq_sqrt β.property.1.le] using
    hall K hK (Real.sqrt (β : ℝ)) (Real.sqrt_le_sqrt (hβbound β (subset_closure hβ))) hν2

end GiantVortex
end
