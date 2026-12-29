module

public import GiantVortex.ReflectedZeroExtensionAC
public import GiantVortex.ReflectedZeroExtensionDeriv
public import GiantVortex.IntervalH2OfACFields

/-! The exact weak H² scalar zero extension, requiring only two zero traces. -/

public section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace GiantVortex.IntervalH2Analysis
open IntervalCalculus

theorem exists_intervalH2_reflected_zero_extension {f₀ f₁ f₂ : ℝ → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (h₀ : MemLp f₀ 2 (volume.restrict (Icc 0 R)))
    (h₁ : MemLp f₁ 2 (volume.restrict (Icc 0 R)))
    (h₂ : MemLp f₂ 2 (volume.restrict (Icc 0 R)))
    (hz₀ : Tendsto f₀ (𝓝[>] 0) (𝓝 0))
    (hz₁ : Tendsto f₁ (𝓝[>] 0) (𝓝 0))
    (hd₀ : ∀ x ∈ Ioi 0, HasDerivAt f₀ (f₁ x) x)
    (hd₁ : ∀ x ∈ Ioi 0, HasDerivAt f₁ (f₂ x) x) :
    ∃ z : IntervalH2 ℝ 0 M,
      (z.val 0 =ᵐ[volume.restrict (Icc 0 M)] fun η => if η < R then f₀ (R - η) else 0) ∧
      (z.val 1 =ᵐ[volume.restrict (Icc 0 M)] fun η => if η < R then -f₁ (R - η) else 0) ∧
      (z.val 2 =ᵐ[volume.restrict (Icc 0 M)] fun η => if η < R then f₂ (R - η) else 0) := by
  have ha₀ := absolutelyContinuous_reflected_zero_extension hR hM
    (fun x hx => hd₀ x hx.1) h₁ hz₀
  have ha₁ := absolutelyContinuous_reflected_zero_extension hR hM
    (fun x hx => (hd₁ x hx.1).neg) h₂.neg (by simpa only [neg_zero, Pi.neg_def] using hz₁.neg)
  have hd₂ : ∀ᵐ η, HasDerivAt (fun x => if x < R then -f₁ (R - x) else 0)
      (if η < R then f₂ (R - η) else 0) η := by
    simpa only [Pi.neg_apply, neg_neg] using
      (ae_hasDerivAt_reflected_zero_extension (R := R) (fun x hx => (hd₁ x hx).neg))
  exact exists_intervalH2_of_ac_fields hM (memLp_reflected_zero_extension_Icc h₀)
    (memLp_reflected_zero_extension_Icc h₁.neg) (memLp_reflected_zero_extension_Icc h₂)
    ha₀ (by simpa only [Pi.neg_apply] using ha₁)
    (ae_hasDerivAt_reflected_zero_extension hd₀) hd₂

end GiantVortex.IntervalH2Analysis
end
