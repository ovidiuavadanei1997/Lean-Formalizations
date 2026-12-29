module

public import GiantVortex.RadialLangerCalculus
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! One-sided Langer traces from a linear scalar bound and a bounded scalar derivative. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

theorem langer_deriv_abs_le_sqrt {f : ℝ → ℝ} {x A B : ℝ}
    (hx : 0 < x) (hf : HasDerivAt f (deriv f x) x)
    (hvalue : |f x| ≤ A * x) (hjet : |deriv f x| ≤ B) :
    |deriv (fun r => Real.sqrt r * f r) x| ≤ (A / 2 + B) * Real.sqrt x := by
  rw [(langer_hasDerivAt hx hf).deriv]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (add_le_add (div_le_div_of_nonneg_right hvalue
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg x)))
    (mul_le_mul_of_nonneg_left hjet (Real.sqrt_nonneg x))).trans_eq ?_
  field_simp [(Real.sqrt_pos.mpr hx).ne']
  rw [Real.sq_sqrt hx.le]
  ring

theorem langer_deriv_tendsto_zero {f : ℝ → ℝ} {A B : ℝ}
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (deriv f x) x)
    (hvalue : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ A * x)
    (hjet : ∀ x ∈ Ioc (0 : ℝ) 1, |deriv f x| ≤ B) :
    Tendsto (deriv (fun r => Real.sqrt r * f r)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => (A / 2 + B) * Real.sqrt x)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      (((Real.continuous_sqrt.tendsto 0).const_mul (A / 2 + B)).mono_left
        nhdsWithin_le_nhds)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  simpa only [Real.norm_eq_abs] using
    langer_deriv_abs_le_sqrt hx.1 (hf x hx.1) (hvalue x hx) (hjet x hx)

end GiantVortex.RadialCore
end
