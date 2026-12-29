module

public import GiantVortex.ModifiedBesselIRecurrences
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Modified Bessel equations for the literal compact-integral I functions
at positive arguments, obtained by differentiating their proved recurrences. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ModifiedBessel

theorem hasDerivAt_I_one_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (I 1) (I 0 x - I 1 x / x) x := by
  refine (hasDerivAt_I_one x).differentiableAt.hasDerivAt.congr_deriv ?_
  field_simp [hx.ne']
  nlinarith only [I_one_add_mul_deriv_I_one x]

theorem hasDerivAt_deriv_I_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (I 0)) (I 0 x - I 1 x / x) x := by
  have h : deriv (I 0) = I 1 := funext (fun y => (hasDerivAt_I_zero y).deriv)
  rw [h]
  exact hasDerivAt_I_one_pos hx

theorem hasDerivAt_deriv_I_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (I 1)) (I 1 x - I 0 x / x + 2 * I 1 x / x ^ 2) x := by
  have heq : deriv (I 1) =ᶠ[𝓝 x] (fun y : ℝ => I 0 y - I 1 y / y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_I_one_pos hy).deriv
  have hd := (hasDerivAt_I_zero x).sub
    ((hasDerivAt_I_one_pos hx).div (hasDerivAt_id x) hx.ne')
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq heq
  simp only [id_eq, mul_one]
  field_simp [hx.ne']
  ring

theorem I_zero_bessel_ode {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (I 0)) x + x * deriv (I 0) x - x ^ 2 * I 0 x = 0 := by
  rw [(hasDerivAt_deriv_I_zero hx).deriv, (hasDerivAt_I_zero x).deriv]
  field_simp [hx.ne']
  ring

theorem I_one_bessel_ode {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (I 1)) x + x * deriv (I 1) x - (x ^ 2 + 1) * I 1 x = 0 := by
  rw [(hasDerivAt_deriv_I_one hx).deriv, (hasDerivAt_I_one_pos hx).deriv]
  field_simp [hx.ne']
  ring

end GiantVortex.ModifiedBessel
end
