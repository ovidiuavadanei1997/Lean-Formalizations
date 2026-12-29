module

public import GiantVortex.NonlinearLeftPolynomialBounds
public import GiantVortex.GaussianPolynomialMonotonicity
import Mathlib.Tactic.FieldSimp

/-! The common weight preserves the quadratic 1/K and cubic 1/K² gains. -/

public section
namespace GiantVortex.NonlinearLeft

/-- Algebraic estimate before taking the weighted supremum. -/
theorem coefficient_bound {a b B G w W r K s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) (hw : 0 ≤ w)
    (hW : w ≤ W) (hr : 0 ≤ r) (hK : 0 < K) (hs : K ≤ s)
    (hG : |G| ≤ B * s) :
    a * |G| * (r * w) + b * (r * w) ^ 2 ≤
      (a * B * W * r + b * W ^ 2 * r ^ 2 / K) * s := by
  have hquad : |G| * w ≤ B * W * s :=
    (mul_le_mul hG hW hw (mul_nonneg hB (hK.le.trans hs))).trans_eq (by ring)
  have hcubic : w ^ 2 ≤ W ^ 2 / K * s := calc
    w ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hw hW 2
    _ = W ^ 2 / K * K := (div_mul_cancel₀ _ hK.ne').symm
    _ ≤ W ^ 2 / K * s := mul_le_mul_of_nonneg_left hs (div_nonneg (sq_nonneg W) hK.le)
  convert add_le_add (mul_le_mul_of_nonneg_left hquad (mul_nonneg ha hr))
    (mul_le_mul_of_nonneg_left hcubic (mul_nonneg hb (sq_nonneg r))) using 1 <;> ring

theorem scalarSource_weighted_sub_bound {β G φ h ψ k B w W r K s D : ℝ}
    (hβ : |β| ≤ 4) (hB : 0 ≤ B) (hw : 0 ≤ w) (hW : w ≤ W)
    (hr : 0 ≤ r) (hK : 0 < K) (hs : K ≤ s) (hG : |G| ≤ B * s)
    (hφ : |φ| ≤ r * w) (hh : |h| ≤ r * w)
    (hψ : |ψ| ≤ r * w) (hk : |k| ≤ r * w)
    (hD : |φ - ψ| + |h - k| ≤ D * w) :
    |scalarSource β G φ h - scalarSource β G ψ k| ≤
      (2 * B * W * r + 15 * W ^ 2 * r ^ 2 / K) * D * (s * w) := by
  have hpoly := scalarSource_sub_bound (β := β) (G := G) hφ hh hψ hk
  have hcoef : 2 * |G| * (r * w) + (3 + 3 * |β|) * (r * w) ^ 2 ≤
      (2 * B * W * r + 15 * W ^ 2 * r ^ 2 / K) * s :=
    (show _ ≤ 2 * |G| * (r * w) + 15 * (r * w) ^ 2 from by
      nlinarith only [mul_le_mul_of_nonneg_right hβ (sq_nonneg (r * w))]).trans
    (coefficient_bound (by norm_num) (by norm_num) hB hw hW hr hK hs hG)
  exact (hpoly.trans (mul_le_mul hcoef hD (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (le_trans (by positivity) hcoef))).trans_eq (by ring)

theorem magneticSource_weighted_sub_bound {G φ h ψ k B w W r K s D : ℝ}
    (hB : 0 ≤ B) (hw : 0 ≤ w) (hW : w ≤ W)
    (hr : 0 ≤ r) (hK : 0 < K) (hs : K ≤ s) (hG : |G| ≤ B * s)
    (hφ : |φ| ≤ r * w) (hh : |h| ≤ r * w) (hψ : |ψ| ≤ r * w)
    (hD : |φ - ψ| + |h - k| ≤ D * w) :
    |magneticSource G φ h - magneticSource G ψ k| ≤
      (4 * B * W * r + 6 * W ^ 2 * r ^ 2 / K) * D * (s * w) := by
  have hcoef := coefficient_bound (a := 4) (b := 6) (by norm_num) (by norm_num)
    hB hw hW hr hK hs hG
  exact ((magneticSource_sub_bound hφ hh hψ).trans
    (mul_le_mul hcoef hD (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (le_trans (by positivity) hcoef))).trans_eq (by ring)

/-- The literal Gaussian weight is bounded by its value at the left endpoint. -/
theorem gaussian_weight_le {c p K x : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (hp : p ≤ 2 * c * K ^ 2) (hx : K ≤ x) :
    (1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2)) ≤ (1 + K) ^ p := by
  exact GaussianInterval.polynomial_gaussian_endpoint_le hc hK hp le_rfl hx

end GiantVortex.NonlinearLeft
end
