module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Retaining the radial factor in H removes the scalar forcing's apparent origin singularity. -/

public section
namespace GiantVortex.RadialCore

theorem scalar_tail_forcing_abs_le {n R u δ γ H φ β : ℝ}
    (hn : 0 ≤ n) (hscale : n ≤ 2 * R ^ 2) (hR : 1 ≤ R)
    (hu : 0 < u) (huR : u ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hγ : |γ| ≤ n / u) (hH : |H| ≤ n * u ^ 2 * δ ^ 2)
    (hφ : |φ| ≤ δ) (hβ : |β| ≤ 4) :
    |(2 * γ * H + H ^ 2 + β * φ ^ 2) * (Real.sqrt u * φ)| ≤
      16 * R ^ 9 * δ ^ 2 := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hn2 : n ^ 2 ≤ 4 * R ^ 4 := by
    nlinarith only [pow_le_pow_left₀ hn hscale 2]
  have hcross : |γ * H| ≤ n ^ 2 * u * δ ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul hγ hH (abs_nonneg H) (div_nonneg hn hu.le)).trans_eq ?_
    field_simp [hu.ne']
  have hnu : n ^ 2 * u ≤ 4 * R ^ 8 := by
    nlinarith only [mul_le_mul hn2 huR hu.le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hR0 4)),
      pow_le_pow_right₀ hR (by decide : 5 ≤ 8)]
  have hδ2 : δ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hδ hδ1 2
  have hHcoarse : |H| ≤ n * u ^ 2 := by
    simpa only [mul_one] using hH.trans
      (mul_le_mul_of_nonneg_left hδ2 (mul_nonneg hn (sq_nonneg u)))
  have hHsquare : H ^ 2 ≤ n ^ 2 * u ^ 4 * δ ^ 2 := by
    nlinarith only [mul_le_mul hHcoarse hH (abs_nonneg H) (mul_nonneg hn (sq_nonneg u)),
      sq_abs H]
  have hnu4 : n ^ 2 * u ^ 4 ≤ 4 * R ^ 8 := by
    nlinarith only [mul_le_mul hn2 (pow_le_pow_left₀ hu.le huR 4) (pow_nonneg hu.le 4)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hR0 4))]
  have hφsquare : φ ^ 2 ≤ δ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg φ) hδ).mpr hφ
  have hR8 : 1 ≤ R ^ 8 := one_le_pow₀ hR
  have hβterm : |β * φ ^ 2| ≤ 4 * R ^ 8 * δ ^ 2 := by
    simpa only [abs_mul, abs_of_nonneg (sq_nonneg φ)] using
      (mul_le_mul hβ hφsquare (sq_nonneg φ) (by norm_num : (0 : ℝ) ≤ 4)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hR8] : 4 ≤ 4 * R ^ 8) (sq_nonneg δ))
  have htri : |2 * γ * H + H ^ 2 + β * φ ^ 2| ≤
      2 * |γ * H| + H ^ 2 + |β * φ ^ 2| := by
    simpa only [mul_assoc 2 γ H, abs_mul 2 (γ * H),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq] using
      (abs_add_le (2 * γ * H + H ^ (2 : ℕ)) (β * φ ^ (2 : ℕ))).trans
        (add_le_add (abs_add_le (2 * γ * H) (H ^ (2 : ℕ)))
          (le_rfl : |β * φ ^ (2 : ℕ)| ≤ |β * φ ^ (2 : ℕ)|))
  have hcoeff : |2 * γ * H + H ^ 2 + β * φ ^ 2| ≤ 16 * R ^ 8 * δ ^ 2 := by
    linarith only [htri, hβterm,
      hcross.trans (mul_le_mul_of_nonneg_right hnu (sq_nonneg δ)),
      hHsquare.trans (mul_le_mul_of_nonneg_right hnu4 (sq_nonneg δ))]
  have hψ : |Real.sqrt u * φ| ≤ R := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg u)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg u) (hφ.trans hδ1)).trans
      ((Real.sqrt_le_sqrt huR).trans (Real.sqrt_le_self_iff.mpr (Or.inr hR)))
  rw [abs_mul]
  refine (mul_le_mul hcoeff hψ (abs_nonneg _) (mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg hR0 8)) (sq_nonneg δ))).trans_eq ?_
  ring

end GiantVortex.RadialCore
end
