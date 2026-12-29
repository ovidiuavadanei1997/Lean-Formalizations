module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An exact primitive for the radial magnetic Volterra kernel. -/

public section
namespace GiantVortex.RadialCore

theorem magnetic_volterra_antiderivative {a : ℝ → ℝ} {x u R d : ℝ}
    (hx : 0 < x) (ha : HasDerivAt a (deriv a x) x)
    (hg : HasDerivAt (fun r => r⁻¹ * deriv a r) d x) :
    HasDerivAt (fun r => (u ^ 2 - r ^ 2) / 2 * (r⁻¹ * deriv a r + 2 / R ^ 2) +
      a r - (1 - r ^ 2 / R ^ 2)) ((u ^ 2 - x ^ 2) / 2 * d) x := by
  convert (((((hasDerivAt_const x (u ^ 2)).fun_sub ((hasDerivAt_id' x).fun_pow 2)).div_const 2).fun_mul
    (hg.add_const (2 / R ^ 2))).fun_add ha).fun_sub
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const (R ^ 2))) using 1
  field_simp [hx.ne']
  ring

end GiantVortex.RadialCore
end
