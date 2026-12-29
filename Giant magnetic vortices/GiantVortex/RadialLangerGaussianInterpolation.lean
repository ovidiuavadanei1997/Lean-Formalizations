module

public import GiantVortex.RadialLangerInterpolation
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-sided Gaussian interpolation consequence for the scalar Langer equation. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem scalar_jet_of_langer_gaussian {f V : ℝ → ℝ} {R L A c H η : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hR : 4 ≤ R) (hL : 1 ≤ L)
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hvalue : ∀ r : ℝ, 0 < r → L ≤ R - r →
      |Real.sqrt r * f r| ≤ A * Real.sqrt R * Real.exp (-c * (R - r) ^ 2))
    (heq : ∀ r : ℝ, 0 < r → deriv (deriv (fun r => Real.sqrt r * f r)) r =
      V r * (Real.sqrt r * f r))
    (hV : ∀ r ∈ Icc (R / 2) (R - L), |V r| ≤ H * (1 + (R - r)) ^ 2)
    (hη : η ∈ Icc L (R / 4)) :
    |f (R - η)| + |deriv f (R - η)| / (1 + η) ≤
      (8 + 8 * H) * A * Real.exp (-c * η ^ 2) := by
  have hη1 : 1 ≤ η := hL.trans hη.1
  have hη0 : 0 ≤ η := (by norm_num : (0 : ℝ) ≤ 1).trans hη1
  have ht0 : 0 < 1 + η := by linarith only [hη1]
  have hd0 : 0 ≤ (1 + η)⁻¹ := (inv_pos.mpr ht0).le
  have hgeometry : ∀ r ∈ Icc (R - η - (1 + η)⁻¹) (R - η),
      R / 2 ≤ r ∧ 1 ≤ r ∧ η ≤ R - r ∧ 1 + (R - r) ≤ 2 * (1 + η) :=
    fun r hr => quarter_core_interval_geometry hR hη1 hη.2 hr
  have ha : 0 < R - η - (1 + η)⁻¹ := by
    have h := (hgeometry _ ⟨le_rfl, sub_le_self _ hd0⟩).2.1
    linarith only [h]
  have hu : 1 ≤ R - η := (hgeometry _ ⟨sub_le_self _ hd0, le_rfl⟩).2.1
  have hRu : R ≤ 4 * (R - η) := by linarith only [hη.2, hR]
  have hlocalvalue : ∀ r ∈ Icc (R - η - (1 + η)⁻¹) (R - η),
      |Real.sqrt r * f r| ≤ Real.sqrt R * (A * Real.exp (-c * η ^ 2)) := by
    intro r hr
    have hg := hgeometry r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hg.2.1
    have hsquare := pow_le_pow_left₀ hη0 hg.2.2.1 2
    have hexp : Real.exp (-c * (R - r) ^ 2) ≤ Real.exp (-c * η ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hsquare hc]
    calc
      _ ≤ A * Real.sqrt R * Real.exp (-c * (R - r) ^ 2) := hvalue r hr0 (hη.1.trans hg.2.2.1)
      _ ≤ A * Real.sqrt R * Real.exp (-c * η ^ 2) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hA (Real.sqrt_nonneg R))
      _ = _ := by ring
  have hlocalcurve : ∀ r ∈ Icc (R - η - (1 + η)⁻¹) (R - η),
      |deriv (deriv (fun r => Real.sqrt r * f r)) r| ≤
        (4 * H) * (1 + η) ^ 2 * (Real.sqrt R * (A * Real.exp (-c * η ^ 2))) := by
    intro r hr
    have hg := hgeometry r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hg.2.1
    have hhalf : r ∈ Icc (R / 2) (R - L) := ⟨hg.1, by linarith only [hr.2, hη.1]⟩
    have hs : 0 ≤ 1 + (R - r) := by linarith only [hg.2.2.1, hη1]
    have hvlocal : |V r| ≤ (4 * H) * (1 + η) ^ 2 := by
      calc
        _ ≤ H * (1 + (R - r)) ^ 2 := hV r hhalf
        _ ≤ H * (2 * (1 + η)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hg.2.2.2 2) hH
        _ = _ := by ring
    rw [heq r hr0, abs_mul]
    exact mul_le_mul hvlocal (hlocalvalue r hr) (abs_nonneg _) (by positivity)
  have h := scalar_jet_of_local_langer_bounds hf (by linarith only [hR] : 0 ≤ R)
    hu hRu (by linarith only [hη1] : 1 ≤ 1 + η) ha
    (mul_nonneg hA (Real.exp_pos _).le) (by positivity : 0 ≤ 4 * H) hlocalvalue hlocalcurve
  convert h using 1
  ring

end GiantVortex.RadialCore
end
