module

public import GiantVortex.GaussianTerminalAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the finite-terminal slope estimate to the inner-window inverse-radius bound. -/

public section
namespace GiantVortex

theorem riccati_inner_absorption {Δ R Λ η c A H B : ℝ}
    (hR : 1 ≤ R) (hΛ : 0 ≤ Λ) (hΛR : Λ ≤ R)
    (hη : 0 ≤ η) (hηΛ : η ≤ Λ) (hc : 0 ≤ c)
    (hlog : Real.log R ≤ c * Λ ^ 2) (hB : 0 ≤ B)
    (hbound : |Δ| ≤ A / R * H * (1 + η) ^ 2 +
      B * (1 + 2 * Λ) * Real.exp (-c * ((2 * Λ) ^ 2 - η ^ 2))) :
    |Δ| ≤ (A * H + 3 * B) / R * (1 + η) ^ 2 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have ht := mul_le_mul_of_nonneg_left
    (gaussian_terminal_absorption hR hΛ hΛR hη hηΛ hc hlog) hB
  have ht' : B * (1 + 2 * Λ) * Real.exp (-c * ((2 * Λ) ^ 2 - η ^ 2)) ≤ 3 * B / R := by
    convert ht using 1 <;> ring
  have hw : 1 ≤ (1 + η) ^ 2 := by nlinarith only [hη, sq_nonneg η]
  have hs := le_mul_of_one_le_right (show 0 ≤ 3 * B / R by positivity) hw
  calc
    _ ≤ A / R * H * (1 + η) ^ 2 + 3 * B / R := hbound.trans (add_le_add le_rfl ht')
    _ ≤ A / R * H * (1 + η) ^ 2 + 3 * B / R * (1 + η) ^ 2 := add_le_add le_rfl hs
    _ = _ := by ring

end GiantVortex
end
