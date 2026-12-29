module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real polynomial weights against a Gaussian on positive intervals. -/

public section
open Set
namespace GiantVortex.GaussianInterval

/-- Exact derivative of the real-power Gaussian weight on its positive-base domain. -/
theorem shifted_weight_hasDerivAt {x c q a : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun t : ℝ => (1 + t) ^ q * Real.exp (-c * (t ^ 2 - a ^ 2)))
      ((q / (1 + x) - 2 * c * x) * (1 + x) ^ q * Real.exp (-c * (x ^ 2 - a ^ 2))) x := by
  have hp := ((hasDerivAt_id x).const_add 1).rpow_const (p := q) (Or.inl hx.ne')
  have he : HasDerivAt (fun t : ℝ => Real.exp (-c * (t ^ 2 - a ^ 2)))
      (Real.exp (-c * (x ^ 2 - a ^ 2)) * (-2 * c * x)) x := by
    convert (((((hasDerivAt_id x).pow 2).sub_const (a ^ 2)).const_mul (-c)).exp) using 1 <;>
      simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hh := hp.mul he
  have hcoeff : 1 * q * (1 + id x) ^ (q - 1) * Real.exp (-c * (x ^ 2 - a ^ 2)) +
      (1 + id x) ^ q * (Real.exp (-c * (x ^ 2 - a ^ 2)) * (-2 * c * x)) =
      (q / (1 + x) - 2 * c * x) * (1 + x) ^ q * Real.exp (-c * (x ^ 2 - a ^ 2)) := by
    simp only [id_eq, Real.rpow_sub_one hx.ne']
    ring
  exact hcoeff ▸ hh

/-- A polynomial Gaussian weight decreases once its Gaussian decay dominates the power. -/
theorem shifted_weight_antitoneOn {c q a K : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hq : q ≤ 2 * c * K ^ 2) :
    AntitoneOn (fun t : ℝ => (1 + t) ^ q * Real.exp (-c * (t ^ 2 - a ^ 2))) (Ici K) := by
  have hb : ∀ x ∈ Ici K, 0 < 1 + x := by
    intro x hx
    have : K ≤ x := hx
    linarith only [hK, this]
  have hd : ∀ x ∈ Ici K, HasDerivAt
      (fun t : ℝ => (1 + t) ^ q * Real.exp (-c * (t ^ 2 - a ^ 2)))
      ((q / (1 + x) - 2 * c * x) * (1 + x) ^ q * Real.exp (-c * (x ^ 2 - a ^ 2))) x :=
    fun x hx => shifted_weight_hasDerivAt (hb x hx)
  have hsgn : ∀ x ∈ Ici K,
      (q / (1 + x) - 2 * c * x) * (1 + x) ^ q * Real.exp (-c * (x ^ 2 - a ^ 2)) ≤ 0 := by
    intro x hx
    have hxK : K ≤ x := hx
    have hx0 : 0 ≤ x := (zero_le_one.trans hK).trans hxK
    have hsq : K ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hK) hxK 2
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * c by positivity)
    have hcx : 0 ≤ 2 * c * x := by positivity
    have hq' : q ≤ 2 * c * x * (1 + x) := by nlinarith only [hq, hmul, hcx]
    have hdiv : q / (1 + x) ≤ 2 * c * x := (div_le_iff₀ (hb x hx)).2 hq'
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdiv)
        (Real.rpow_nonneg (hb x hx).le q)) (Real.exp_pos _).le
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici K)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hsgn x (interior_subset hx))

/-- Endpoint decay after the polynomial--Gaussian cutoff.  The exponent is real. -/
theorem polynomial_gaussian_endpoint_le {c q K η T : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hq : q ≤ 2 * c * K ^ 2)
    (hKη : K ≤ η) (hηT : η ≤ T) :
    (1 + T) ^ q * Real.exp (-c * (T ^ 2 - η ^ 2)) ≤ (1 + η) ^ q := by
  simpa only [sub_self, mul_zero, Real.exp_zero, mul_one] using
    shifted_weight_antitoneOn (a := η) hc hK hq hKη (hKη.trans hηT) hηT

end GiantVortex.GaussianInterval
end
