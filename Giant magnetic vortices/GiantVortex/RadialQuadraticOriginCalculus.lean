module

public import GiantVortex.RadialLinearBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generic regular-singular calculus for the quadratic origin barrier. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem quadratic_barrier_hasDerivAt (C ε x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun r => C * r ^ 2 + ε / r ^ 2)
      (2 * C * x - 2 * ε / x ^ 3) x := by
  convert (((hasDerivAt_id' x).fun_pow 2).const_mul C).add
    ((hasDerivAt_const x ε).fun_div ((hasDerivAt_id' x).fun_pow 2) (pow_ne_zero 2 hx)) using 1
  field_simp
  ring

theorem quadratic_barrier_deriv_hasDerivAt (C ε x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (deriv (fun r => C * r ^ 2 + ε / r ^ 2))
      (2 * C + 6 * ε / x ^ 4) x := by
  have heq : deriv (fun r => C * r ^ 2 + ε / r ^ 2) =ᶠ[𝓝 x]
      (fun r => 2 * C * r - 2 * ε / r ^ 3) :=
    (eventually_ne_nhds hx).mono (fun r hr => (quadratic_barrier_hasDerivAt C ε r hr).deriv)
  apply HasDerivAt.congr_of_eventuallyEq (h₁ := heq)
  convert ((hasDerivAt_id' x).const_mul (2 * C)).fun_sub
    ((hasDerivAt_const x (2 * ε)).fun_div ((hasDerivAt_id' x).fun_pow 3) (pow_ne_zero 3 hx)) using 1
  field_simp
  ring

theorem quadratic_barrier_radial_operator (C ε x : ℝ) (hx : x ≠ 0) :
    x ^ 2 * (2 * C + 6 * ε / x ^ 4) + x * (2 * C * x - 2 * ε / x ^ 3) =
      4 * (C * x ^ 2 + ε / x ^ 2) := by
  field_simp
  ring

end GiantVortex.RadialOrigin
end
