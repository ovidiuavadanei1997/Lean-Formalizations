module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Pointwise positivity and comparison for the limiting magnetic momentum. -/

public section
open Real
namespace GiantVortex.InterfaceWKB

theorem momentum_bounds {β η G : ℝ} (hβ : 0 < β) (hη : 2 ≤ η)
    (hG : sqrt β * η ≤ G) :
    0 < G ^ 2 - β ∧ G / 2 ≤ sqrt (G ^ 2 - β) ∧ sqrt (G ^ 2 - β) ≤ G := by
  have htwo : 2 * sqrt β ≤ G :=
    (show 2 * sqrt β ≤ sqrt β * η by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hη (sqrt_nonneg β)).trans hG
  have hG0 : 0 ≤ G := (mul_nonneg zero_le_two (sqrt_nonneg β)).trans htwo
  exact
    let hs : (2 * sqrt β) ^ 2 ≤ G ^ 2 :=
      (sq_le_sq₀ (mul_nonneg zero_le_two (sqrt_nonneg β)) hG0).mpr htwo
    let hfour : 4 * β ≤ G ^ 2 := by nlinarith only [hs, sq_sqrt hβ.le]
    ⟨by linarith only [hfour, hβ],
      le_sqrt_of_sq_le (by nlinarith only [hfour]),
      sqrt_le_iff.mpr ⟨hG0, sub_le_self _ hβ.le⟩⟩

end GiantVortex.InterfaceWKB
end
