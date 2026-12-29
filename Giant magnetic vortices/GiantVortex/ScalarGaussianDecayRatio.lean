module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian ratios from the lower negative logarithmic slope. -/

public section
open Set
namespace GiantVortex.ScalarGaussianDecay

theorem ratio_le_of_log_slope {f fp : ℝ → ℝ} {K R c : ℝ}
    (hd : ∀ x ∈ Ico K R, HasDerivAt f (fp x) x)
    (hf : ∀ x ∈ Ico K R, 0 < f x)
    (hslope : ∀ x ∈ Ico K R, 2 * c * x ≤ -fp x / f x) :
    ∀ x ∈ Ico K R, ∀ y ∈ Ico K R, x ≤ y →
      f y / f x ≤ Real.exp (-c * (y ^ 2 - x ^ 2)) := by
  have hprod : ∀ x ∈ Ico K R,
      HasDerivAt (fun t => f t * Real.exp (c * t ^ 2))
        (Real.exp (c * x ^ 2) * (fp x + 2 * c * x * f x)) x := by
    intro x hx
    have he := (((hasDerivAt_id x).pow 2).const_mul c).exp
    have hp := (hd x hx).mul he
    simp only [Pi.mul_def, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hp
    convert hp using 1
    ring
  have hanti : AntitoneOn (fun t => f t * Real.exp (c * t ^ 2)) (Ico K R) :=
    antitoneOn_of_deriv_nonpos (convex_Ico K R)
      (fun x hx => (hprod x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hprod x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hprod x (interior_subset hx)).deriv]
        apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        have hb := (le_div_iff₀ (hf x (interior_subset hx))).mp (hslope x (interior_subset hx))
        linarith only [hb])
  intro x hx y hy hxy
  have hb := hanti hx hy hxy
  have hr : f y / f x ≤ Real.exp (c * x ^ 2) / Real.exp (c * y ^ 2) :=
    (div_le_div_iff₀ (hf x hx) (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hb)
  rw [← Real.exp_sub] at hr
  convert hr using 1
  congr 1
  ring

end GiantVortex.ScalarGaussianDecay
end
