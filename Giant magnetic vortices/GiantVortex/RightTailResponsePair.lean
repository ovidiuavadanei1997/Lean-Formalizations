module

public import GiantVortex.RightTailResponseLinear
import GiantVortex.RightTailGreenJets
import GiantVortex.ExteriorBesselGreenJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common linear estimate for both components of the planar and translated
radial responses. The paired output uses the sum over three weighted suprema. -/

public section
open Set
open scoped BoundedContinuousFunction
namespace GiantVortex.RightTail

theorem exists_response (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Ioo (0 : ℝ) 4) (K : Ioi (0 : ℝ)) (r : Option ℝ),
      1 ≤ (K : ℝ) →
      4 * ρ < min (Real.sqrt (2 * (β : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      large r (Real.sqrt 2) → large r (Real.sqrt (2 * (β : ℝ))) →
      ∃ V : ((Ici (K : ℝ) →ᵇ ℝ) × (Ici (K : ℝ) →ᵇ ℝ)) →L[ℝ] ExteriorC2Space β K,
        ∀ u, acts r ρ u (V u) ∧ ‖V u‖ ≤ C * Real.exp (-ρ * (K : ℝ)) * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_green_jets ρ hρ
  refine ⟨6*C, by positivity, ?_⟩
  intro β K r hK hg hm hμ
  have ha := hg.trans_le (min_le_left _ _)
  have hb := hg.trans_le (min_le_right _ _)
  have hm4 : Real.sqrt (2 : ℝ) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hμ4 : Real.sqrt (2 * (β : ℝ)) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [β.property.2]⟩
  apply lift_response
  intro u
  have hu := norm_nonneg u
  have hG := force_bound (Real.sqrt 2 + ρ) u.1
  have hH := force_bound (Real.sqrt (2 * (β : ℝ)) + ρ) u.2
  obtain ⟨G, hcG, hdG, hbG, hvG⟩ := h r _ K ‖u‖
    (by linarith only [hρ, ha, hb]) hm4 hK hm hu 1 _ hG.1 (fun t ht =>
      (hG.2 t ht).trans (mul_le_mul_of_nonneg_right (norm_fst_le u) (Real.exp_pos _).le))
  obtain ⟨H, hcH, hdH, hbH, hvH⟩ := h r _ K ‖u‖
    (by linarith only [hρ, ha]) hμ4 hK hμ hu 0 _ hH.1 (fun t ht =>
      (hH.2 t ht).trans (mul_le_mul_of_nonneg_right (norm_snd_le u) (Real.exp_pos _).le))
  have hB : 0 ≤ 2 * (C * ‖u‖ * Real.exp (-ρ * (K : ℝ))) := by positivity
  obtain ⟨z, hz, hzn⟩ := ModifiedBessel.exists_exterior_pair_of_jet_bounds β K hB
    hcG hcH hdG hdH (fun j y =>
      (add_le_add (hbG j y y.property) (hbH j y y.property)).trans_eq (two_mul _).symm)
  exact ⟨z, fun y => ⟨⟨(hvG y y.property).1, (hz 0 y).1.trans (hvG y y.property).2⟩,
    ⟨(hvH y y.property).1, (hz 0 y).2.trans (hvH y y.property).2⟩⟩, hzn.trans_eq (by ring)⟩

end GiantVortex.RightTail
end
