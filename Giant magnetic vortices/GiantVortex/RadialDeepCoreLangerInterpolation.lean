module

public import GiantVortex.RadialLangerInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rescaling the local Langer estimate while retaining the square-root amplitude ratio. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem scalar_jet_of_rescaled_local_langer_bounds
    {f : ℝ → ℝ} {n R u S H : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hn : 2 ≤ n) (hR : 0 ≤ R) (hu : 1 ≤ u) (hun : u ≤ n)
    (hS : 0 ≤ S) (hH : 0 ≤ H)
    (hvalue : ∀ r ∈ Icc (u - u / n) u,
      |Real.sqrt r * f r| ≤ Real.sqrt R * S)
    (hcurve : ∀ r ∈ Icc (u - u / n) u,
      |deriv (deriv (fun r => Real.sqrt r * f r)) r| ≤
        H * (n / u) ^ 2 * (Real.sqrt R * S)) :
    |f u| + |deriv f u| ≤ (8 + 2 * H) * n * Real.sqrt R * S := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hsR : 0 ≤ Real.sqrt R := by simpa only [Real.sqrt_zero] using Real.sqrt_le_sqrt hR
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have ht : 1 ≤ n / u := (le_div_iff₀ hu0).mpr (by simpa only [one_mul] using hun)
  have ht0 : 0 < n / u := zero_lt_one.trans_le ht
  have hlen : u / n ≤ u / 2 := (div_le_iff₀ hn0).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left hn hu0.le])
  have ha : 0 < u - u / n := sub_pos.mpr (hlen.trans_lt (half_lt_self hu0))
  have hscaled : 0 ≤ (Real.sqrt R / Real.sqrt u) * S :=
    mul_nonneg (div_nonneg hsR hsu.le) hS
  have heqamp : Real.sqrt u * ((Real.sqrt R / Real.sqrt u) * S) = Real.sqrt R * S := by
    rw [← mul_assoc, mul_div_cancel₀ _ hsu.ne']
  have hi := scalar_jet_of_local_langer_bounds (R := u) (u := u) (t := n / u)
    (S := (Real.sqrt R / Real.sqrt u) * S) hf hu0.le hu
    (by linarith only [hu0]) ht (by simpa only [inv_div] using ha) hscaled hH
    (fun r hr => (hvalue r (by simpa only [inv_div] using hr)).trans_eq heqamp.symm)
    (fun r hr => by simpa only [heqamp] using hcurve r (by simpa only [inv_div] using hr))
  have hmul := mul_le_mul_of_nonneg_left hi ht0.le
  have hv : |f u| ≤ (n / u) * |f u| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (abs_nonneg (f u))
  have hjet : |f u| + |deriv f u| ≤ (n / u) * (|f u| + |deriv f u| / (n / u)) := by
    simpa only [mul_add, mul_div_cancel₀ _ ht0.ne', add_comm] using add_le_add_right hv |deriv f u|
  have htn : n / u ≤ n := (div_le_iff₀ hu0).mpr (le_mul_of_one_le_right hn0.le hu)
  have hsu1 : 1 ≤ Real.sqrt u := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hu
  have hratio : Real.sqrt R / Real.sqrt u ≤ Real.sqrt R :=
    (div_le_iff₀ hsu).mpr (le_mul_of_one_le_right hsR hsu1)
  have hamp : (Real.sqrt R / Real.sqrt u) * S ≤ Real.sqrt R * S :=
    mul_le_mul_of_nonneg_right hratio hS
  have hC : 0 ≤ 8 + 2 * H := by linarith only [hH]
  have hampC := mul_le_mul_of_nonneg_left hamp hC
  have hprod := mul_le_mul htn hampC (mul_nonneg hC hscaled) hn0.le
  convert hjet.trans (hmul.trans hprod) using 1
  ring

end GiantVortex.RadialCore
end
