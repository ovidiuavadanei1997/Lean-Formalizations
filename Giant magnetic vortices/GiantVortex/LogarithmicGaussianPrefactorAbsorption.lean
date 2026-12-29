module

public import GiantVortex.GaussianLogWindowTail
import GiantVortex.PhysicalEndpointWindowGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A strict logarithmic decay margin absorbs any fixed prefactor into
the eventual radius threshold. The inverse-square prefactor is one and
therefore does not depend on the chosen logarithmic coefficient. -/

public section
open Filter
namespace GiantVortex

theorem eventually_prefactor_logarithmic_tail_le_inv_sq {c A : ℝ}
    (hc : 0 < c) (hA : 1 + 1 / (c / 4) ≤ A) (C : ℝ) :
    ∀ᶠ R : ℝ in atTop,
      C * Real.exp (-c * (A * Real.sqrt (Real.log R)) ^ 2) ≤ 1 / R ^ 2 := by
  have hApos : 0 < A := lt_of_lt_of_le
    (add_pos zero_lt_one (one_div_pos.mpr (div_pos hc (by norm_num)))) hA
  filter_upwards [physical_endpoint_window_eventually C (c / 2) 0 A
    (half_pos hc) hApos] with R hR
  have htail : Real.exp (-(c / 2) * (A * Real.sqrt (Real.log R)) ^ 2) ≤ 1 / R ^ 2 := by
    have hquarter : (2 * c) / 4 = c / 2 := by ring
    have heighth : (2 * c) / 8 = c / 4 := by ring
    simpa only [hquarter] using NonlinearLeft.logarithmic_tail_le_inv_sq (c := 2 * c)
      (mul_pos (by norm_num) hc) (by simpa only [heighth] using hA)
      (by linarith only [hR.1])
  have hsplit : C * Real.exp (-c * (A * Real.sqrt (Real.log R)) ^ 2) =
      (C * Real.exp (-(c / 2) * (A * Real.sqrt (Real.log R)) ^ 2)) *
        Real.exp (-(c / 2) * (A * Real.sqrt (Real.log R)) ^ 2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  exact hsplit.trans_le ((mul_le_mul_of_nonneg_right hR.2.2.2.1
    (Real.exp_pos _).le).trans ((one_mul _).trans_le htail))

end GiantVortex
end
