module

public import GiantVortex.RadialLeadingRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Algebraic energy refinements with constants fixed before the auxiliary cutoff. -/

public section
namespace GiantVortex.RadialLocalization

theorem refined_energy_bound {n β B R L E CE CR : ℝ}
    (hn : 0 < n) (hβ : 0 ≤ β) (hβB : β ≤ B) (hL : 0 < L)
    (hCE : 0 ≤ CE) (hCR : 0 ≤ CR) (henergy : E ≤ CE * n) (hscale : R ^ 2 ≤ CR * n)
    (hcut : n ^ 2 / R ^ 2 + β / 4 * ((1 - 1 / L) * R) ^ 2 ≤
      (1 + β * (L * R) ^ 2 / n ^ 2) * E) :
    n ^ 2 / R ^ 2 + β / 4 * R ^ 2 ≤
      E + (B * CR / (2 * L)) * n + B * CE * CR * L ^ 2 := by
  have hB : 0 ≤ B := hβ.trans hβB

  have hKE : (β * (L * R) ^ 2 / n ^ 2) * E ≤ B * CE * CR * L ^ 2 := by
    calc
      (β * (L * R) ^ 2 / n ^ 2) * E ≤ (β * (L * R) ^ 2 / n ^ 2) * (CE * n) :=
        mul_le_mul_of_nonneg_left henergy (by positivity)
      _ = (β * CE * L ^ 2 / n) * R ^ 2 := by field_simp
      _ ≤ (β * CE * L ^ 2 / n) * (CR * n) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = β * CE * CR * L ^ 2 := by field_simp
      _ ≤ B * CE * CR * L ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hβB hCE) hCR) (sq_nonneg L)

  have hθ : 1 - (1 - 1 / L) ^ 2 ≤ 2 / L := by
    simp only [div_eq_mul_inv, one_mul]
    nlinarith only [sq_nonneg L⁻¹]
  have hθscaled := mul_le_mul_of_nonneg_left hθ (show 0 ≤ β / 4 * R ^ 2 by positivity)
  have hRβ : β / (2 * L) * R ^ 2 ≤ B / (2 * L) * (CR * n) :=
    mul_le_mul (div_le_div_of_nonneg_right hβB (by positivity)) hscale
      (sq_nonneg R) (by positivity)

  have hpotential : β / 4 * R ^ 2 ≤
      β / 4 * ((1 - 1 / L) * R) ^ 2 + (B * CR / (2 * L)) * n := by
    calc
      β / 4 * R ^ 2 = β / 4 * ((1 - 1 / L) * R) ^ 2 +
          β / 4 * R ^ 2 * (1 - (1 - 1 / L) ^ 2) := by ring
      _ ≤ β / 4 * ((1 - 1 / L) * R) ^ 2 + β / 4 * R ^ 2 * (2 / L) :=
        add_le_add le_rfl hθscaled
      _ = β / 4 * ((1 - 1 / L) * R) ^ 2 + β / (2 * L) * R ^ 2 := by ring
      _ ≤ β / 4 * ((1 - 1 / L) * R) ^ 2 + (B * CR / (2 * L)) * n := by
        convert add_le_add (le_refl (β / 4 * ((1 - 1 / L) * R) ^ 2)) hRβ using 1; ring
  nlinarith only [hcut, hKE, hpotential]

theorem defect_le_three_errors {n s d CT A G L : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hCT : 0 ≤ CT) (hA : 0 ≤ A) (hG : 0 ≤ G) (hL : 0 < L)
    (hdef : s * n / 2 * d ≤ CT * Real.sqrt n + A * n / L + G * L ^ 2) :
    d ≤ (2 * (CT + A + G + 1) / s) * (1 / Real.sqrt n + 1 / L + L ^ 2 / n) := by
  let K : ℝ := CT + A + G + 1
  have hCK : CT ≤ K := by dsimp [K]; linarith only [hA, hG]
  have hAK : A ≤ K := by dsimp [K]; linarith only [hCT, hG]
  have hGK : G ≤ K := by dsimp [K]; linarith only [hCT, hA]
  have h1 := mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg n)
  have h2 := mul_le_mul_of_nonneg_right hAK (div_nonneg hn.le hL.le)
  have h3 := mul_le_mul_of_nonneg_right hGK (sq_nonneg L)
  have hsum : CT * Real.sqrt n + A * n / L + G * L ^ 2 ≤
      K * (Real.sqrt n + n / L + L ^ 2) := by
    calc
      CT * Real.sqrt n + A * n / L + G * L ^ 2 =
          CT * Real.sqrt n + A * (n / L) + G * L ^ 2 := by ring
      _ ≤ K * Real.sqrt n + K * (n / L) + K * L ^ 2 := add_le_add (add_le_add h1 h2) h3
      _ = K * (Real.sqrt n + n / L + L ^ 2) := by ring
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hns : n / Real.sqrt n = Real.sqrt n := (div_eq_iff hsn.ne').mpr (by
    nlinarith only [Real.sq_sqrt hn.le])
  have hid : (s * n / 2) * ((2 * K / s) * (1 / Real.sqrt n + 1 / L + L ^ 2 / n)) =
      K * (Real.sqrt n + n / L + L ^ 2) := by
    calc
      (s * n / 2) * ((2 * K / s) * (1 / Real.sqrt n + 1 / L + L ^ 2 / n)) =
          K * (n / Real.sqrt n + n / L + L ^ 2) := by field_simp
      _ = K * (Real.sqrt n + n / L + L ^ 2) := by rw [hns]
  apply (mul_le_mul_iff_right₀ (show 0 < s * n / 2 by positivity)).mp
  change s * n / 2 * d ≤ (s * n / 2) * ((2 * K / s) * (1 / Real.sqrt n + 1 / L + L ^ 2 / n))
  rw [hid]
  exact hdef.trans hsum

end GiantVortex.RadialLocalization
end
