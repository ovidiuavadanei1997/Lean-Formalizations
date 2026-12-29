module

public import GiantVortex.IntervalH2ACJets
import Mathlib.Tactic.FinCases

/-! Constructing the full weak H² graph from three actual L² fields. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalH2Analysis

theorem exists_intervalH2_of_ac_fields {a b : ℝ} (hab : a < b)
    {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : MemLp f₀ 2 (volume.restrict (Icc a b)))
    (h₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (h₂ : MemLp f₂ 2 (volume.restrict (Icc a b)))
    (ha₀ : AbsolutelyContinuousOnInterval f₀ a b)
    (ha₁ : AbsolutelyContinuousOnInterval f₁ a b)
    (hd₀ : ∀ᵐ x, HasDerivAt f₀ (f₁ x) x)
    (hd₁ : ∀ᵐ x, HasDerivAt f₁ (f₂ x) x) :
    ∃ z : IntervalH2 ℝ a b,
      (z.val 0 =ᵐ[volume.restrict (Icc a b)] f₀) ∧
      (z.val 1 =ᵐ[volume.restrict (Icc a b)] f₁) ∧
      (z.val 2 =ᵐ[volume.restrict (Icc a b)] f₂) := by
  let v : PiLp 2 (fun _ : Fin 3 => Lp ℝ 2 (volume.restrict (Icc a b))) :=
    WithLp.toLp 2 ![h₀.toLp f₀, h₁.toLp f₁, h₂.toLp f₂]
  refine ⟨⟨v, ?_⟩, h₀.coeFn_toLp, h₁.coeFn_toLp, h₂.coeFn_toLp⟩
  intro i φ hφ _hc hs
  fin_cases i
  · refine weak_identity_of_ac hab _ _ ha₀ h₀.coeFn_toLp ?_ φ hφ hs
    filter_upwards [hd₀, (ae_restrict_iff' measurableSet_Icc).mp h₁.coeFn_toLp]
      with x hx he hm
    exact (he ((uIcc_of_le hab.le) ▸ hm)).symm ▸ hx
  · exact weak_identity_of_ac hab _ _ ha₁ h₁.coeFn_toLp
      ((hd₁.and ((ae_restrict_iff' measurableSet_Icc).mp h₂.coeFn_toLp)).mono
        (fun x ⟨hx, he⟩ hm => (he ((uIcc_of_le hab.le) ▸ hm)).symm ▸ hx)) φ hφ hs

end GiantVortex.IntervalH2Analysis
end
