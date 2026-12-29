module

public import GiantVortex.WeberHalfLineScalarInverse
public import GiantVortex.UniformNormalizedWeberModel
public import GiantVortex.InterfaceParameterWindow
import Mathlib.Tactic.NormNum

/-! Actual limiting scalar inverse families, chosen uniformly in the parameter
before any finite cutoff, radial minimizer, or radial index. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

/-- On a compact parameter set the actual Weber model supplies the entire family
of literal scalar inverses, with unrestricted decaying half-line uniqueness. -/
theorem exists_uniform_weber_half_line_scalar_inverse
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
        ∃ d dp : ℝ → ℝ,
        ∃ B : ∀ T : ℝ, K < T → C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
          d K = 1 ∧ (∀ x ∈ Ici K, 0 < d x) ∧
          (∀ x ∈ Ici K, HasDerivAt d (dp x) x ∧
            HasDerivAt dp (((β : ℝ) * x ^ 2 - β) * d x) x) ∧
          Tendsto d atTop (𝓝 0) ∧
          (∀ T : ℝ, ∀ hKT : K < T, ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
            value (B T hKT F) x = response d (companion d K) (IccExtend hKT.le F) K T x ∧
            velocity (B T hKT F) x = responseJet d dp (companion d K) (companionJet d dp K)
              (IccExtend hKT.le F) K T x) ∧
          (∀ T : ℝ, ∀ hKT : K < T, ∀ F : C(Icc K T, ℝ), ∃ v vp : ℝ → ℝ,
            ContinuousOn v (Ici K) ∧ ContinuousOn vp (Ici K) ∧
            (∀ x : Icc K T, v x = value (B T hKT F) x ∧ vp x = velocity (B T hKT F) x) ∧
            (∀ x ∈ Ici K, HasDerivWithinAt v (vp x) (Ici K) x) ∧
            (∀ x ∈ Ico K T, HasDerivWithinAt vp
              (((β : ℝ) * x ^ 2 - β) * v x + IccExtend hKT.le F x) (Ico K T) x) ∧
            (∀ x ∈ Ioi T, HasDerivWithinAt vp (((β : ℝ) * x ^ 2 - β) * v x) (Ioi T) x) ∧
            v K = 0 ∧ Tendsto v atTop (𝓝 0) ∧
            (∀ u up : ℝ → ℝ,
              ContinuousOn u (Ici K) → ContinuousOn up (Ici K) →
              (∀ x ∈ Ici K, HasDerivWithinAt u (up x) (Ici K) x) →
              (∀ x ∈ Ico K T, HasDerivWithinAt up
                (((β : ℝ) * x ^ 2 - β) * u x + IccExtend hKT.le F x) (Ico K T) x) →
              (∀ x ∈ Ioi T, HasDerivWithinAt up (((β : ℝ) * x ^ 2 - β) * u x) (Ioi T) x) →
              u K = 0 → Tendsto u atTop (𝓝 0) →
              ∀ x ∈ Ici K, u x = v x ∧ up x = vp x)) := by
  obtain ⟨b, _, hb, _, _, hβbound⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  obtain ⟨K₀, hK₀, _C, _hC, hmodel⟩ :=
    exists_uniform_normalized_weber_model (Real.sqrt_pos.mpr hb)
  refine ⟨K₀, hK₀, ?_⟩
  intro K hK β hβJ
  have hνlo : Real.sqrt b ≤ Real.sqrt (β : ℝ) :=
    Real.sqrt_le_sqrt (hβbound β (subset_closure hβJ))
  have hνhi : Real.sqrt (β : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,
      by simpa only [show (2 : ℝ) ^ 2 = 4 from by norm_num] using β.property.2.le⟩
  obtain ⟨d, dp, _hdc, _hdpc, hdK, hdlim, hstate, _hratio⟩ :=
    hmodel (Real.sqrt (β : ℝ)) hνlo hνhi K hK
  have hjets : ∀ x ∈ Ici K, HasDerivAt d (dp x) x ∧
      HasDerivAt dp (((β : ℝ) * x ^ 2 - β) * d x) x :=
    fun x hx => ⟨(hstate x hx).2.1,
      (hstate x hx).2.2.1.congr_deriv
        (by rw [Real.sq_sqrt β.property.1.le])⟩
  have hpos : ∀ x ∈ Ici K, 0 < d x := fun x hx => (hstate x hx).1
  have hall := fun T hKT => WeberHalfLineScalarInverse.exists_inverse_of_decaying_model
    β.property.1 (T := T) hKT d dp hjets hpos hdlim
  choose B hformula hcharacterization using hall
  exact ⟨d, dp, B, hdK, hpos, hjets, hdlim, hformula, hcharacterization⟩

end GiantVortex
end
