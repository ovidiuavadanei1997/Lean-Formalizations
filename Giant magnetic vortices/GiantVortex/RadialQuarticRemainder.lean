module

public import GiantVortex.PositiveEndpointComparison
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Integrating the weighted magnetic equation twice using endpoint limits. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem quadratic_flux_bound {g F : ℝ → ℝ} {ρ c K : ℝ}
    (hd : ∀ x ∈ Ioc 0 ρ, HasDerivAt g (F x) x)
    (hF : ∀ x ∈ Ioc 0 ρ, 0 ≤ F x ∧ F x ≤ 2 * K * x)
    (hc : Tendsto g (𝓝[>] 0) (𝓝 c)) :
    ∀ x ∈ Ioc 0 ρ, c ≤ g x ∧ g x - c ≤ K * x ^ 2 := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hupper : ∀ x ∈ Ioc 0 ρ, g x - (c + K * x ^ 2) ≤ 0 := by
    apply le_limit_of_deriv_nonpos (d := fun x => F x - 2 * K * x)
    · intro x hx
      convert (hd x hx).fun_sub ((hasDerivAt_const x c).add
        (((hasDerivAt_id' x).pow 2).const_mul K)) using 1
      ring
    · intro x hx
      exact sub_nonpos.mpr (hF x hx).2
    · simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_self] using
        hc.sub ((tendsto_const_nhds (x := c)).add ((tendsto_const_nhds (x := K)).mul (hr.pow 2)))
  exact fun x hx => ⟨limit_le_of_deriv_nonneg hd (fun y hy => (hF y hy).1) hc x hx,
    by linarith only [hupper x hx]⟩

theorem quartic_primitive_bound {a g : ℝ → ℝ} {ρ c K : ℝ}
    (hd : ∀ x ∈ Ioc 0 ρ, HasDerivAt a (x * g x) x)
    (hg : ∀ x ∈ Ioc 0 ρ, c ≤ g x ∧ g x - c ≤ K * x ^ 2)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 1)) :
    ∀ x ∈ Ioc 0 ρ,
      0 ≤ a x - (1 + c / 2 * x ^ 2) ∧
      a x - (1 + c / 2 * x ^ 2) ≤ K / 4 * x ^ 4 := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hremD : ∀ x ∈ Ioc 0 ρ,
      HasDerivAt (fun r => a r - (1 + c / 2 * r ^ 2)) (x * (g x - c)) x := by
    intro x hx
    convert (hd x hx).fun_sub ((hasDerivAt_const x (1 : ℝ)).add
      (((hasDerivAt_id' x).pow 2).const_mul (c / 2))) using 1
    ring
  have hrem0 : Tendsto (fun r => a r - (1 + c / 2 * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_self] using
      ha.sub ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := c / 2)).mul (hr.pow 2)))
  have hupper : ∀ x ∈ Ioc 0 ρ,
      (a x - (1 + c / 2 * x ^ 2)) - K / 4 * x ^ 4 ≤ 0 := by
    apply le_limit_of_deriv_nonpos (d := fun x => x * (g x - c) - K * x ^ 3)
    · intro x hx
      convert (hremD x hx).fun_sub (((hasDerivAt_id' x).pow 4).const_mul (K / 4)) using 1
      ring
    · intro x hx
      have h := mul_le_mul_of_nonneg_left (hg x hx).2 hx.1.le
      nlinarith only [h]
    · simpa only [zero_pow (by decide : 4 ≠ 0), mul_zero, sub_zero] using
        hrem0.sub ((tendsto_const_nhds (x := K / 4)).mul (hr.pow 4))
  exact fun x hx => ⟨limit_le_of_deriv_nonneg hremD
    (fun y hy => mul_nonneg hy.1.le (sub_nonneg.mpr (hg y hy).1)) hrem0 x hx,
    sub_nonpos.mp (hupper x hx)⟩

end GiantVortex.RadialOrigin
end
