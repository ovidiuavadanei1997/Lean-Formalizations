module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact value and inward derivative of the physical magnetic discrepancy. -/

public section
namespace GiantVortex.RadialCore

theorem magnetic_discrepancy_value {a : ℝ → ℝ} {n R x : ℝ}
    (hR : R ≠ 0) (hx : x < R) :
    n / (R - x) * a (R - x) - (n / (R - x) - n * (R - x) / R ^ 2) =
      n / (R - x) * (a (R - x) - (1 - (R - x) ^ 2 / R ^ 2)) := by
  field_simp [hR, (sub_pos.mpr hx).ne']

theorem magnetic_discrepancy_deriv {a : ℝ → ℝ} {n R x : ℝ}
    (hR : R ≠ 0) (hx : x < R)
    (ha : HasDerivAt a (deriv a (R - x)) (R - x)) :
    deriv (fun s => n / (R - s) * a (R - s) -
      (n / (R - s) - n * (R - s) / R ^ 2)) x =
      n / (R - x) ^ 2 * (a (R - x) - (1 - (R - x) ^ 2 / R ^ 2)) -
        n / (R - x) * (deriv a (R - x) + 2 * (R - x) / R ^ 2) := by
  have hr := (hasDerivAt_id x).const_sub R
  have hdiv := (hasDerivAt_const x n).div hr (sub_pos.mpr hx).ne'
  have hd := (hdiv.fun_mul (ha.comp x hr)).fun_sub
    (hdiv.fun_sub ((hr.const_mul n).div_const (R ^ 2)))
  refine hd.deriv.trans ?_
  simp only [Function.comp_apply, id_eq, Pi.div_apply]
  field_simp [hR, (sub_pos.mpr hx).ne']
  ring

end GiantVortex.RadialCore
end
