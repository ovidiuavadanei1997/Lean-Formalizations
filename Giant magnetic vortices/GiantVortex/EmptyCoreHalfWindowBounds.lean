module

public import GiantVortex.EmptyCorePotentialAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform elementary gauge bounds on the half-radius window. -/

public section
namespace GiantVortex.EmptyCore

theorem half_window_gauge_bounds {N R η : ℝ} (hN : 0 ≤ N) (hR : 2 ≤ R)
    (hη : 0 ≤ η) (hηR : η ≤ R / 2) (hq : N / R ^ 2 ≤ 2) :
    0 ≤ N / (R - η) - N * (R - η) / R ^ 2 ∧
      N / (R - η) - N * (R - η) / R ^ 2 ≤ 6 * η := by
  have hRp : 0 < R := by linarith only [hR]
  have hu : 0 < R - η := by linarith only [hRp, hηR]
  rw [gauge_factorization N R (R - η) hRp.ne' hu.ne', sub_sub_cancel]
  have hq0 : 0 ≤ N / R ^ 2 := div_nonneg hN (sq_nonneg R)
  refine ⟨by positivity, ?_⟩
  have hf : (R + (R - η)) / (R - η) ≤ 3 := by
    apply (div_le_iff₀ hu).mpr
    linarith only [hηR]
  calc
    N / R ^ 2 * η * (R + (R - η)) / (R - η) =
        (N / R ^ 2 * η) * ((R + (R - η)) / (R - η)) := by ring
    _ ≤ (N / R ^ 2 * η) * 3 := mul_le_mul_of_nonneg_left hf (mul_nonneg hq0 hη)
    _ ≤ 6 * η := by nlinarith only [mul_le_mul_of_nonneg_right hq hη]

theorem half_window_gauge_jet_bounds {N R η : ℝ} (hN : 0 ≤ N) (hR : 2 ≤ R)
    (hηR : η ≤ R / 2) (hq : N / R ^ 2 ≤ 2) :
    0 ≤ N / (R - η) ^ 2 + N / R ^ 2 ∧
      N / (R - η) ^ 2 + N / R ^ 2 ≤ 10 := by
  have hRp : 0 < R := by linarith only [hR]
  have hu : 0 < R - η := by linarith only [hRp, hηR]
  have hNs : N ≤ 2 * R ^ 2 := (div_le_iff₀ (sq_pos_of_pos hRp)).mp hq
  have hratio : R ^ 2 ≤ 4 * (R - η) ^ 2 := by
    nlinarith only [sq_nonneg (R - 2 * η), mul_nonneg hRp.le (by linarith only [hηR] : 0 ≤ R - 2 * η)]
  have hquot : N / (R - η) ^ 2 ≤ 8 := by
    apply (div_le_iff₀ (sq_pos_of_pos hu)).mpr
    linarith only [hNs, hratio]
  exact ⟨by positivity, by linarith only [hquot, hq]⟩

end GiantVortex.EmptyCore
end
