module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Endpoint and ratio bounds for the literal finite WKB model functions. -/

public section
namespace GiantVortex.RecessiveSelection

/-- The model amplitudes are at most one when the symbol is at least one. -/
theorem model_amplitude_le_one {p : ℝ} (hp : 1 ≤ p) :
    0 < (Real.sqrt p)⁻¹ ∧ (Real.sqrt p)⁻¹ ≤ 1 := by
  have hs : 1 ≤ Real.sqrt p := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hp
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hs), by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one hs⟩

/-- The fixed left amplitude cancels exactly against the growing amplitude. -/
theorem model_growth_identity {p pL s : ℝ} :
    ((1 / 2 : ℝ) * (Real.sqrt p)⁻¹ * Real.exp s) * (Real.sqrt pL)⁻¹ =
      Real.exp (2 * s) * ((1 / 2 : ℝ) * (Real.sqrt pL)⁻¹) *
        ((Real.sqrt p)⁻¹ * Real.exp (-s)) := by
  have he : Real.exp (2 * s) * Real.exp (-s) = Real.exp s := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = ((1 / 2 : ℝ) * (Real.sqrt pL)⁻¹ * (Real.sqrt p)⁻¹) * Real.exp s := by ring
    _ = ((1 / 2 : ℝ) * (Real.sqrt pL)⁻¹ * (Real.sqrt p)⁻¹) *
        (Real.exp (2 * s) * Real.exp (-s)) := by rw [he]
    _ = _ := by ring

/-- Two-sided mode comparisons convert the exact model cancellation into a
uniform growth ratio without any polynomial radius prefactor. -/
theorem frame_growth_comparison {d g dl gl D G DL GL E : ℝ}
    (hD : 0 < D) (hG : 0 < G) (hGL : 0 < GL)
    (hE : 0 ≤ E) (hd : D / 2 ≤ d) (hg : g ≤ 2 * G)
    (hdl : dl ≤ 2 * DL) (hgl : GL / 2 ≤ gl)
    (hdl0 : 0 ≤ dl) (hmodel : G * DL = E * GL * D) :
    g * dl ≤ 16 * E * gl * d := by
  have hgl0 : 0 ≤ gl := (half_pos hGL).le.trans hgl
  have hprod : GL * D ≤ 4 * (gl * d) := by
    have h := mul_le_mul hgl hd (half_pos hD).le hgl0
    nlinarith only [h]
  calc
    g * dl ≤ (2 * G) * (2 * DL) := mul_le_mul hg hdl hdl0 (by positivity)
    _ = 4 * (E * GL * D) := by rw [mul_mul_mul_comm, ← hmodel]; ring
    _ = 4 * E * (GL * D) := by ring
    _ ≤ 4 * E * (4 * (gl * d)) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring

end GiantVortex.RecessiveSelection
end
