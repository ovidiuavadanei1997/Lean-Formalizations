module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The Langer substitution in the scalar radial equation, on the positive ray. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem langer_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ}
    (hx : 0 < x) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun r => Real.sqrt r * f r)
      (f x / (2 * Real.sqrt x) + Real.sqrt x * f') x := by
  convert (Real.hasDerivAt_sqrt hx.ne').fun_mul hf using 1
  ring

theorem langer_derivative_hasDerivAt {f : ℝ → ℝ} {f' f'' x : ℝ}
    (hx : 0 < x) (hf : HasDerivAt f f' x) (hf' : HasDerivAt (deriv f) f'' x) :
    HasDerivAt (fun r => f r / (2 * Real.sqrt r) + Real.sqrt r * deriv f r)
      (Real.sqrt x * f'' + f' / Real.sqrt x - f x / (4 * x * Real.sqrt x)) x := by
  convert (hf.fun_div ((Real.hasDerivAt_sqrt hx.ne').const_mul 2)
    (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr hx))).fun_add
    ((Real.hasDerivAt_sqrt hx.ne').fun_mul hf') using 1
  rw [hf.deriv]
  field_simp [hx.ne', Real.sqrt_ne_zero'.mpr hx]
  rw [Real.sq_sqrt hx.le]
  ring

theorem langer_second_deriv {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hx : 0 < x) :
    deriv (deriv (fun r => Real.sqrt r * f r)) x =
      Real.sqrt x * deriv (deriv f) x + deriv f x / Real.sqrt x -
        f x / (4 * x * Real.sqrt x) := by
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (deriv f r) r :=
    fun r hr => ((hf.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  have heq : deriv (fun r => Real.sqrt r * f r) =ᶠ[nhds x]
      (fun r => f r / (2 * Real.sqrt r) + Real.sqrt r * deriv f r) :=
    Filter.mem_of_superset (Ioi_mem_nhds hx)
      (fun r hr => (langer_hasDerivAt hr (hd r hr)).deriv)
  exact heq.deriv_eq.trans (langer_derivative_hasDerivAt hx (hd x hx) hdd).deriv

theorem langer_equation {f P : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hx : 0 < x)
    (hEq : deriv (deriv f) x + x⁻¹ * deriv f x = P x * f x) :
    deriv (deriv (fun r => Real.sqrt r * f r)) x =
      (P x - 1 / (4 * x ^ 2)) * (Real.sqrt x * f x) := by
  rw [langer_second_deriv hf hx, eq_sub_of_add_eq hEq]
  field_simp [hx.ne', Real.sqrt_ne_zero'.mpr hx]
  rw [Real.sq_sqrt hx.le]
  ring

end GiantVortex.RadialCore
end
