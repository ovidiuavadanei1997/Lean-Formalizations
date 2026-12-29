module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary positive-ray integrals used for the deep-core source estimate. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialCore

theorem integral_one_div_sq_le_one {b : ℝ} (hb : 1 ≤ b) :
    (∫ r in (1 : ℝ)..b, 1 / r ^ 2) ≤ 1 := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hi : IntervalIntegrable (fun r : ℝ => 1 / r ^ 2) volume 1 b :=
    ((continuousOn_const.div (continuousOn_id.pow 2)
      (fun r hr => pow_ne_zero 2 (ne_of_gt (zero_lt_one.trans_le hr.1)))) :
      ContinuousOn (fun r : ℝ => 1 / r ^ 2) (Icc 1 b)).intervalIntegrable_of_Icc hb
  have hd : ∀ r ∈ uIcc (1 : ℝ) b, HasDerivAt (fun s : ℝ => -s⁻¹) (1 / r ^ 2) r := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le ((uIcc_of_le hb) ▸ hr).1)
    convert ((hasDerivAt_id' r).inv hr0).neg using 1; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [hFTC]
  have hnonneg : 0 ≤ b⁻¹ := inv_nonneg.mpr hb0.le
  norm_num only [inv_one]
  linarith only [hnonneg]

end GiantVortex.RadialCore
end
