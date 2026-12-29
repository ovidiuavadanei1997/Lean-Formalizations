module

public import GiantVortex.BoundedSecondDerivativeDecay
public import GiantVortex.DerivativeLimitZero
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordinary right-endpoint classification from literal interface equations,
weak signs, and left normalization. No radial sequence or complete BVP is
assumed, and this module does not assert a source theorem certificate. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.InterfaceEndpoint

/-- The literal interface equations and weak signs force the superconducting
right endpoint and vanishing first derivatives. -/
theorem right_limits_of_interface_equations
    {β : ℝ} {Φ Γ : ℝ → ℝ} (hβ : 0 < β)
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hΦeq : ∀ y, deriv (deriv Φ) y = Γ y ^ 2 * Φ y + β * Φ y * (Φ y ^ 2 - 1))
    (hΓeq : ∀ y, deriv (deriv Γ) y = 2 * Γ y * Φ y ^ 2)
    (hΦ0 : ∀ y, 0 ≤ Φ y) (hΦ1 : ∀ y, Φ y ≤ 1)
    (hΦderiv : ∀ y, 0 ≤ deriv Φ y)
    (hΓ0 : ∀ y, 0 ≤ Γ y) (hΓderiv : ∀ y, deriv Γ y ≤ 0)
    (_hΦleft : Tendsto Φ atBot (𝓝 0))
    (hΓleft : Tendsto (fun y => Γ y + Real.sqrt β * y) atBot (𝓝 0)) :
    Tendsto Φ atTop (𝓝 1) ∧ Tendsto Γ atTop (𝓝 0) ∧
      Tendsto (deriv Φ) atTop (𝓝 0) ∧ Tendsto (deriv Γ) atTop (𝓝 0) := by
  have hΦmono : Monotone Φ := monotone_of_deriv_nonneg (hΦ.differentiable (by norm_num)) hΦderiv
  have hΓanti : Antitone Γ := antitone_of_deriv_nonpos (hΓ.differentiable (by norm_num)) hΓderiv
  have hΦbdd : BddAbove (range Φ) := ⟨1, by rintro z ⟨y, rfl⟩; exact hΦ1 y⟩
  have hΓbdd : BddBelow (range Γ) := ⟨0, by rintro z ⟨y, rfl⟩; exact hΓ0 y⟩
  let ell : ℝ := ⨆ y, Φ y
  let g : ℝ := ⨅ y, Γ y
  have hΦlimit : Tendsto Φ atTop (𝓝 ell) := tendsto_atTop_ciSup hΦmono hΦbdd
  have hΓlimit : Tendsto Γ atTop (𝓝 g) := tendsto_atTop_ciInf hΓanti hΓbdd
  have hell0 : 0 ≤ ell := ge_of_tendsto hΦlimit (Eventually.of_forall hΦ0)
  have hell1 : ell ≤ 1 := le_of_tendsto hΦlimit (Eventually.of_forall hΦ1)
  have hg0 : 0 ≤ g := ge_of_tendsto hΓlimit (Eventually.of_forall hΓ0)
  let DΦ : ℝ := g ^ 2 * ell + β * ell * (ell ^ 2 - 1)
  let DΓ : ℝ := 2 * g * ell ^ 2
  have hΦeqFun : deriv (deriv Φ) = (fun y => Γ y ^ 2 * Φ y + β * Φ y * (Φ y ^ 2 - 1)) := funext hΦeq
  have hΓeqFun : deriv (deriv Γ) = (fun y => 2 * Γ y * Φ y ^ 2) := funext hΓeq
  have hΦsecond : Tendsto (deriv (deriv Φ)) atTop (𝓝 DΦ) := by
    simpa only [hΦeqFun, DΦ] using ((hΓlimit.pow 2).mul hΦlimit).add
      (((tendsto_const_nhds (x := β)).mul hΦlimit).mul
        ((hΦlimit.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))))
  have hΓsecond : Tendsto (deriv (deriv Γ)) atTop (𝓝 DΓ) := by
    simpa only [hΓeqFun, DΓ] using ((tendsto_const_nhds (x := (2 : ℝ))).mul hΓlimit).mul (hΦlimit.pow 2)
  have hΦbound : ∀ᶠ y in atTop, |deriv (deriv Φ) y| ≤ |DΦ| + 1 :=
    (hΦsecond.abs.eventually_lt_const (by linarith : |DΦ| < |DΦ| + 1)).mono fun _ hy => hy.le
  have hΓbound : ∀ᶠ y in atTop, |deriv (deriv Γ) y| ≤ |DΓ| + 1 :=
    (hΓsecond.abs.eventually_lt_const (by linarith : |DΓ| < |DΓ| + 1)).mono fun _ hy => hy.le
  have hΦdlimit : Tendsto (deriv Φ) atTop (𝓝 0) :=
    Calculus.tendsto_deriv_zero_of_tendsto_of_second_deriv_bounded Φ ell (|DΦ| + 1) hΦ hΦlimit
      (add_nonneg (abs_nonneg _) zero_le_one) hΦbound
  have hΓdlimit : Tendsto (deriv Γ) atTop (𝓝 0) :=
    Calculus.tendsto_deriv_zero_of_tendsto_of_second_deriv_bounded Γ g (|DΓ| + 1) hΓ hΓlimit
      (add_nonneg (abs_nonneg _) zero_le_one) hΓbound
  have hDΦzero : DΦ = 0 := Calculus.deriv_limit_eq_zero_of_tendsto (deriv Φ) 0 DΦ hΦ.differentiable_deriv_two hΦdlimit hΦsecond
  have hDΓzero : DΓ = 0 := Calculus.deriv_limit_eq_zero_of_tendsto (deriv Γ) 0 DΓ hΓ.differentiable_deriv_two hΓdlimit hΓsecond
  have hΦzero : ell = 0 → ∀ y, Φ y = 0 := fun hell y =>
    le_antisymm (by
      have hu : Φ y ≤ ell := ge_of_tendsto hΦlimit ((eventually_ge_atTop y).mono fun z hz => hΦmono hz)
      simpa only [hell] using hu) (hΦ0 y)
  have hΓsecondzero : ell = 0 → ∀ y, deriv (deriv Γ) y = 0 := fun hell y => by
    simp only [hΓeq, hΦzero hell, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hΓdconst : ell = 0 → ∀ y, deriv Γ y = deriv Γ 0 := fun hell y =>
    is_const_of_deriv_eq_zero hΓ.differentiable_deriv_two (hΓsecondzero hell) y 0
  have hΓd0 : ell = 0 → deriv Γ 0 = 0 := fun hell =>
    tendsto_nhds_unique
      (tendsto_const_nhds.congr' (Eventually.of_forall fun y => (hΓdconst hell y).symm)) hΓdlimit
  have hΓconstant : ell = 0 → ∀ y, Γ y = Γ 0 := fun hell y =>
    is_const_of_deriv_eq_zero (hΓ.differentiable (by norm_num))
      (fun z => (hΓdconst hell z).trans (hΓd0 hell)) y 0
  have hΓaffineBot : Tendsto (fun y : ℝ => Γ 0 + Real.sqrt β * y) atBot atBot :=
    tendsto_atBot_add_const_left atBot (Γ 0) (tendsto_id.const_mul_atBot (Real.sqrt_pos.mpr hβ))
  have hellne : ell ≠ 0 := fun hell =>
    (not_tendsto_nhds_of_tendsto_atBot hΓaffineBot 0)
      (by simpa only [hΓconstant hell] using hΓleft)
  have hellpos : 0 < ell := lt_of_le_of_ne hell0 (Ne.symm hellne)
  have hgzero : g = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hDΓzero).resolve_right (pow_ne_zero 2 hellne))).resolve_left (by norm_num)
  have hscalar : β * ell * (ell ^ 2 - 1) = 0 := by
    simpa only [DΦ, hgzero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] using hDΦzero
  have hellsq : ell ^ 2 = 1 := sub_eq_zero.mp
    ((mul_eq_zero.mp hscalar).resolve_left (mul_ne_zero (ne_of_gt hβ) hellne))
  have helleq : ell = 1 := by nlinarith only [hellsq, hell0]
  exact ⟨by simpa only [helleq] using hΦlimit, by simpa only [hgzero] using hΓlimit, hΦdlimit, hΓdlimit⟩

end GiantVortex.InterfaceEndpoint
end
