module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial losses in the two endpoint corrections are absorbed while
retaining a common Gaussian rate and constant. -/

public section
namespace GiantVortex

theorem radius_sq_gaussian_product_le {R T c w : ℝ} (hR : 0 < R)
    (hw : w ≤ c / 4) (hlog : Real.log R ≤ (c / 8) * T ^ 2) :
    R ^ 2 * Real.exp (w * T ^ 2) * Real.exp (-c * T ^ 2) ≤
      Real.exp (-(c / 2) * T ^ 2) := by
  have hpow : R ^ 2 = Real.exp ((2 : ℕ) * Real.log R) := by
    rw [Real.exp_nat_mul, Real.exp_log hR]
  rw [hpow, ← Real.exp_add, ← Real.exp_add]
  have hwt := mul_le_mul_of_nonneg_right hw (sq_nonneg T)
  exact Real.exp_le_exp.mpr (by nlinarith only [hlog, hwt])

theorem gaussian_product_le_half_rate {T c w : ℝ} (hw : w ≤ c / 2) :
    Real.exp (w * T ^ 2) * Real.exp (-c * T ^ 2) ≤ Real.exp (-(c / 2) * T ^ 2) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg T)])

/-- The scalar and magnetic endpoint losses retain one common Gaussian rate. -/
theorem endpoint_correction_sum_le {R T c w A C Qs Qg Xs Xg : ℝ}
    (hR : 1 ≤ R) (hwindow : 1 + T ≤ R) (hc : 0 ≤ c)
    (hw : w ≤ c / 4) (hlog : Real.log R ≤ (c / 8) * T ^ 2)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hs : Xs ≤ A * Real.exp (w * T ^ 2) * Qs)
    (hg : Xg ≤ 6 * R * (1 + T) * Real.exp (w * T ^ 2) * Qg)
    (hQs : Qs ≤ C * Real.exp (-c * T ^ 2))
    (hQg : Qg ≤ C * Real.exp (-c * T ^ 2))
    (hT : 0 ≤ T) :
    Xs + Xg ≤ C * (A + 6) * Real.exp (-(c / 2) * T ^ 2) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hhalf := gaussian_product_le_half_rate (T := T) (c := c)
    (hw.trans (by linarith only [hc]))
  have hradius := radius_sq_gaussian_product_le hRpos hw hlog
  have hs' : Xs ≤ A * C * Real.exp (-(c / 2) * T ^ 2) := calc
    Xs ≤ A * Real.exp (w * T ^ 2) * (C * Real.exp (-c * T ^ 2)) :=
      hs.trans (mul_le_mul_of_nonneg_left hQs (mul_nonneg hA (Real.exp_pos _).le))
    _ = A * C * (Real.exp (w * T ^ 2) * Real.exp (-c * T ^ 2)) := by ring
    _ ≤ A * C * Real.exp (-(c / 2) * T ^ 2) :=
      mul_le_mul_of_nonneg_left hhalf (mul_nonneg hA hC)
  have hRT : R * (1 + T) ≤ R ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hwindow hRpos.le
  have hg' : Xg ≤ 6 * C * Real.exp (-(c / 2) * T ^ 2) := calc
    Xg ≤ 6 * R * (1 + T) * Real.exp (w * T ^ 2) * (C * Real.exp (-c * T ^ 2)) :=
      hg.trans (mul_le_mul_of_nonneg_left hQg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hRpos.le)
          (by linarith only [hT])) (Real.exp_pos _).le))
    _ = 6 * C * (R * (1 + T) * Real.exp (w * T ^ 2) * Real.exp (-c * T ^ 2)) := by ring
    _ ≤ 6 * C * (R ^ 2 * Real.exp (w * T ^ 2) * Real.exp (-c * T ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hRT (Real.exp_pos _).le) (Real.exp_pos _).le)
        (mul_nonneg (by norm_num) hC)
    _ ≤ 6 * C * Real.exp (-(c / 2) * T ^ 2) :=
      mul_le_mul_of_nonneg_left hradius (mul_nonneg (by norm_num) hC)
  calc
    Xs + Xg ≤ A * C * Real.exp (-(c / 2) * T ^ 2) +
      6 * C * Real.exp (-(c / 2) * T ^ 2) := add_le_add hs' hg'
    _ = C * (A + 6) * Real.exp (-(c / 2) * T ^ 2) := by ring

end GiantVortex
end
