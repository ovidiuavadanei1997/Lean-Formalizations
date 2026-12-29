module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Consequences of small WKB frame errors, with explicit uniform constants. -/

public section
namespace GiantVortex.RecessiveSelection

/-- Small value and signed derivative errors give two-sided frame estimates. -/
theorem mode_bounds {D G d g dp gp ed eg p : ℝ}
    (hp : 0 < p) (hD : 0 < D) (hG : 0 < G)
    (hd : d = D * (1 + ed)) (hg : g = G * (1 + eg))
    (hed : |ed| ≤ 1 / 4) (heg : |eg| ≤ 1 / 4)
    (hdp : |dp / (p * D) + 1| ≤ 1 / 4)
    (hgp : |gp / (p * G) - 1| ≤ 1 / 4) :
    D / 2 ≤ d ∧ d ≤ 2 * D ∧ G / 2 ≤ g ∧ g ≤ 2 * G ∧
      |dp| ≤ 2 * p * D ∧ |gp| ≤ 2 * p * G := by
  have hed' := abs_le.mp hed
  have heg' := abs_le.mp heg
  have hdp' : |dp / (p * D)| ≤ 2 := abs_le.mpr (by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdp
    constructor <;> linarith only [hlo, hhi])
  have hgp' : |gp / (p * G)| ≤ 2 := abs_le.mpr (by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hgp
    constructor <;> linarith only [hlo, hhi])
  have hdpb : |dp| ≤ 2 * p * D := by
    rw [abs_div, abs_of_pos (mul_pos hp hD)] at hdp'
    have h := (div_le_iff₀ (mul_pos hp hD)).mp hdp'
    simpa only [mul_assoc] using h
  have hgpb : |gp| ≤ 2 * p * G := by
    rw [abs_div, abs_of_pos (mul_pos hp hG)] at hgp'
    have h := (div_le_iff₀ (mul_pos hp hG)).mp hgp'
    simpa only [mul_assoc] using h
  refine ⟨?_, ?_, ?_, ?_, hdpb, hgpb⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hed'.1 hD.le, hd, hD]
  · nlinarith only [mul_le_mul_of_nonneg_left hed'.2 hD.le, hd, hD]
  · nlinarith only [mul_le_mul_of_nonneg_left heg'.1 hG.le, hg, hG]
  · nlinarith only [mul_le_mul_of_nonneg_left heg'.2 hG.le, hg, hG]

/-- Each nonnegative term is bounded by a small total frame error. -/
theorem split_frame_error {ed eg edp egp dp gp p D G δ : ℝ}
    (hp : 0 ≤ p) (hδ : δ ≤ 1 / 4)
    (herr : |ed| + |eg| + |edp| / p + |egp| / p +
      |dp / (p * D) + 1| + |gp / (p * G) - 1| ≤ δ) :
    |ed| ≤ 1 / 4 ∧ |eg| ≤ 1 / 4 ∧
      |dp / (p * D) + 1| ≤ 1 / 4 ∧ |gp / (p * G) - 1| ≤ 1 / 4 := by
  have h := herr.trans hδ
  have h₁ := div_nonneg (abs_nonneg edp) hp
  have h₂ := div_nonneg (abs_nonneg egp) hp
  have h₃ := abs_nonneg (dp / (p * D) + 1)
  have h₄ := abs_nonneg (gp / (p * G) - 1)
  have h₅ := abs_nonneg ed
  have h₆ := abs_nonneg eg
  constructor
  · linarith only [h, h₁, h₂, h₃, h₄, h₆]
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h, h₁, h₂, h₃, h₄, h₅, h₆]

end GiantVortex.RecessiveSelection
end
