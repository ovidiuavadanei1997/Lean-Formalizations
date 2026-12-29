module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Filter
open scoped Topology

namespace GiantVortex.RightTailRatioLimits

/-- The literal relative error is exactly the weighted additive remainder. -/
theorem relative_error_eq_weighted_remainder {x A mu y : ℝ} (hA : A ≠ 0) :
    x / (A * Real.exp (-mu * y)) - 1 =
      Real.exp (mu * y) * (x - A * Real.exp (-mu * y)) / A := by
  rw [show -mu * y = -(mu * y) by ring, Real.exp_neg]
  field_simp [hA, Real.exp_ne_zero]

/-- A strictly faster additive exponential estimate gives the actual leading
ratio limit, with an arbitrary nonzero real leading coefficient. -/
theorem tendsto_ratio_one_of_additive_exp_bound {u : ℝ → ℝ}
    {A mu kappa C Y : ℝ} (hA : A ≠ 0) (hkappa : 0 < kappa)
    (hbound : ∀ y : ℝ, Y ≤ y →
      |u y - A * Real.exp (-mu * y)| ≤ C * Real.exp (-(mu + kappa) * y)) :
    Tendsto (fun y => u y / (A * Real.exp (-mu * y))) atTop (nhds 1) := by
  have hlim : Tendsto (fun y : ℝ => (C / |A|) * Real.exp (-kappa * y))
      atTop (nhds 0) := by
    have he : Tendsto (fun y : ℝ => Real.exp (-kappa * y)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hkappa))
    simpa only [mul_zero] using he.const_mul (C / |A|)
  have hdiff : Tendsto (fun y => u y / (A * Real.exp (-mu * y)) - 1)
      atTop (nhds 0) := by
    apply squeeze_zero_norm' (a := fun y => (C / |A|) * Real.exp (-kappa * y))
    · filter_upwards [eventually_ge_atTop Y] with y hy
      have hden : 0 < |A| * Real.exp (-mu * y) :=
        mul_pos (abs_pos.mpr hA) (Real.exp_pos _)
      have hid : u y / (A * Real.exp (-mu * y)) - 1 =
          (u y - A * Real.exp (-mu * y)) / (A * Real.exp (-mu * y)) := by
        field_simp [hA, Real.exp_ne_zero]
      rw [Real.norm_eq_abs, hid, abs_div, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ (C * Real.exp (-(mu + kappa) * y)) /
            (|A| * Real.exp (-mu * y)) :=
          div_le_div_of_nonneg_right (hbound y hy) hden.le
        _ = (C / |A|) * Real.exp (-kappa * y) := by
          have he : Real.exp (-(mu + kappa) * y) =
              Real.exp (-mu * y) * Real.exp (-kappa * y) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [he]
          field_simp [abs_ne_zero.mpr hA, Real.exp_ne_zero]
    · exact hlim
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const 1

end GiantVortex.RightTailRatioLimits

end
