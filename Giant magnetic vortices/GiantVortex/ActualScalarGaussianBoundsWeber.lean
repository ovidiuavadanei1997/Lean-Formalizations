module

public import GiantVortex.UniformNormalizedWeberModel
public import GiantVortex.InterfaceParameterWindow
import Mathlib.Tactic.NormNum

/-! Uniform estimates for the normalized decaying Weber state, retaining its full jets. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ActualScalarGaussianBounds

/-- The uniform Weber construction retains its lower slope and Gaussian ratio. -/
theorem exists_weber_estimates (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ m : ℝ, 0 < m ∧ (∀ β ∈ J, m ≤ Real.sqrt (β : ℝ)) ∧
      ∃ B : ℝ, 0 < B ∧ ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
        ∃ d dp : ℝ → ℝ, Continuous d ∧ Continuous dp ∧ d K = 1 ∧
          Tendsto d atTop (𝓝 0) ∧
          (∀ x ∈ Ici K, 0 < d x ∧ HasDerivAt d (dp x) x ∧
            HasDerivAt dp (((β : ℝ) * x ^ 2 - β) * d x) x ∧
            m / 4 * (1 + x) ≤ -dp x / d x ∧ |dp x| ≤ B * (1 + x) * d x) ∧
          (∀ x ∈ Ici K, ∀ s ∈ Ici x,
            d s / d x ≤ Real.exp (-(m / 8) * (s ^ 2 - x ^ 2))) := by
  obtain ⟨b, _, hb, _, _, hβbound⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  obtain ⟨K₀, hK₀, B, hB, hmodel⟩ :=
    exists_uniform_normalized_weber_model (Real.sqrt_pos.mpr hb)
  refine ⟨Real.sqrt b, Real.sqrt_pos.mpr hb,
    fun β hβ => Real.sqrt_le_sqrt (hβbound β (subset_closure hβ)),
    B, hB, K₀, hK₀, fun K hK β hβ => ?_⟩
  have hνhi : Real.sqrt (β : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by simpa only [show (2 : ℝ) ^ 2 = 4 from by norm_num] using β.property.2.le⟩
  obtain ⟨d, dp, hdc, hdpc, hdK, hdlim, hstate, hratio⟩ :=
    hmodel (Real.sqrt (β : ℝ)) (Real.sqrt_le_sqrt (hβbound β (subset_closure hβ))) hνhi K hK
  refine ⟨d, dp, hdc, hdpc, hdK, hdlim, fun x hx =>
    ⟨(hstate x hx).1, (hstate x hx).2.1,
      (hstate x hx).2.2.1.congr_deriv (by rw [Real.sq_sqrt β.property.1.le]),
      (hstate x hx).2.2.2.1, ?_⟩, hratio⟩
  exact (div_le_iff₀ (hstate x hx).1).mp
    (by simpa only [abs_div, abs_neg, abs_of_pos (hstate x hx).1] using (hstate x hx).2.2.2.2)

end GiantVortex.ActualScalarGaussianBounds
end
