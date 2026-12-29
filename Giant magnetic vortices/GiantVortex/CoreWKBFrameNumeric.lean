module

public import GiantVortex.RecessiveFrameNumeric
import Mathlib.Tactic.Linarith

/-! The finite-frame error controls the mode slopes and recessive correction jet. -/

public section
namespace GiantVortex.CoreWKB

theorem frame_slopes_and_error {D G d g dp gp ed eg edp egp p δ : ℝ}
    (hp : 0 < p) (hD : 0 < D) (hG : 0 < G)
    (hd : d = D * (1 + ed)) (hg : g = G * (1 + eg)) (hδ : δ ≤ 1 / 4)
    (herr : |ed| + |eg| + |edp| / p + |egp| / p +
      |dp / (p * D) + 1| + |gp / (p * G) - 1| ≤ δ) :
    |dp| ≤ 4 * p * d ∧ |gp| ≤ 4 * p * g ∧ |ed| + |edp| / p ≤ δ := by
  obtain ⟨hed, heg, hdp, hgp⟩ := RecessiveSelection.split_frame_error hp.le hδ herr
  obtain ⟨hdlo, _, hglo, _, hdjet, hgjet⟩ := RecessiveSelection.mode_bounds hp hD hG hd hg hed heg hdp hgp
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [hdjet, mul_le_mul_of_nonneg_left hdlo hp.le]
  · nlinarith only [hgjet, mul_le_mul_of_nonneg_left hglo hp.le]
  · linarith only [herr, abs_nonneg eg, div_nonneg (abs_nonneg egp) hp.le,
      abs_nonneg (dp / (p * D) + 1), abs_nonneg (gp / (p * G) - 1)]

end GiantVortex.CoreWKB
end
