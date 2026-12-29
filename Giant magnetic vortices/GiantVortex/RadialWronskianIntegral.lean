module

public import GiantVortex.PositiveFiniteEndpointFundamentalTheorem
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! A forced scalar equation gives the radial Wronskian integral from a genuine origin limit. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialCore

theorem wronskian_hasDerivAt_forcing {u v : ℝ → ℝ} {V F x : ℝ}
    (hu : HasDerivAt u (deriv u x) x)
    (hu' : HasDerivAt (deriv u) (V * u x + F) x)
    (hv : HasDerivAt v (deriv v x) x)
    (hv' : HasDerivAt (deriv v) (V * v x) x) :
    HasDerivAt (fun r => deriv u r * v r - u r * deriv v r) (F * v x) x := by
  convert (hu'.fun_mul hv).fun_sub (hu.fun_mul hv') using 1
  ring

theorem wronskian_eq_integral_of_forcing {u v V F : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t)
    (hu : ∀ x ∈ Ioc 0 t, HasDerivAt u (deriv u x) x)
    (hu' : ∀ x ∈ Ioc 0 t, HasDerivAt (deriv u) (V x * u x + F x) x)
    (hv : ∀ x ∈ Ioc 0 t, HasDerivAt v (deriv v x) x)
    (hv' : ∀ x ∈ Ioc 0 t, HasDerivAt (deriv v) (V x * v x) x)
    (hi : IntervalIntegrable (fun x => F x * v x) volume 0 t)
    (hzero : Tendsto (fun r => deriv u r * v r - u r * deriv v r)
      (𝓝[>] 0) (𝓝 0)) :
    deriv u t * v t - u t * deriv v t = ∫ x in (0 : ℝ)..t, F x * v x := by
  simpa only [sub_zero] using
    (RadialOrigin.integral_zero_to_of_hasDerivAt ht
      (fun x hx => wronskian_hasDerivAt_forcing (hu x hx) (hu' x hx) (hv x hx) (hv' x hx))
      hi hzero).symm

end GiantVortex.RadialCore
end
