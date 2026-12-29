module

public import GiantVortex.Frozen.InterfaceTheoremV1
public import GiantVortex.CHMOGaussianBarrier
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Left Gaussian bound in the actual affine phase

The affine remainder is nonnegative because its actual derivative is positive
and its limit at minus infinity is zero. Thus Γ(-x)≥√β x without a parameter
continuity or phase-bound hypothesis. A quadratic-curvature comparison then
gives a scalar Gaussian bound uniform for any supplied positive lower bound b.
This is an ordinary estimate for any supplied literal interface BVP; it does
not yet assert gauge-remainder bounds, higher derivatives or parameter norms.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.InterfaceLeftGaussian

private theorem signs_of_solution {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) :
    ∀ y : ℝ, 0 < U.1 y ∧ U.1 y < 1 ∧ 0 < deriv U.1 y ∧ 0 < U.2 y ∧
      -Real.sqrt (β : ℝ) < deriv U.2 y ∧ deriv U.2 y < 0 ∧
      0 < deriv (deriv U.2) y := by
  obtain ⟨V, _hV, huniq, hs, _hH⟩ :=
    interface_exists_unique (β : ℝ) β.property.1 β.property.2
  have heq : U = V := huniq U hU
  simpa only [heq] using hs

/-- Nonnegativity of the affine remainder follows from the literal BVP,
with no derivative endpoint or sign hypothesis on the supplied competitor. -/
theorem affine_remainder_nonneg {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) (y : ℝ) :
    0 ≤ U.2 y + Real.sqrt (β : ℝ) * y := by
  let g : ℝ → ℝ := fun t => U.2 t + Real.sqrt (β : ℝ) * t
  have hd (t : ℝ) : HasDerivAt g (deriv U.2 t + Real.sqrt (β : ℝ)) t := by
    simpa only [g, id_eq, mul_one] using
      ((hU.2.1.differentiable (by norm_num) t).hasDerivAt.fun_add
        ((hasDerivAt_id t).const_mul (Real.sqrt (β : ℝ))))
  have hm : Monotone g := monotone_of_deriv_nonneg
    (fun t => (hd t).differentiableAt) (fun t => by
      rw [(hd t).deriv]
      linarith only [(signs_of_solution hU t).2.2.2.2.1])
  apply le_of_tendsto hU.2.2.2.2.2.1
  filter_upwards [eventually_le_atBot y] with t ht
  exact hm ht

private theorem second_deriv_reflect (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun t : ℝ => f (-t))) x = deriv (deriv f) (-x) := by
  have hd : deriv (fun t : ℝ => f (-t)) = fun t => -deriv f (-t) := by
    funext t
    exact deriv_comp_neg f t
  rw [hd]
  rw [deriv.fun_neg, deriv_comp_neg, neg_neg]

/-- Uniform scalar Gaussian decay in the original affine normalization.
Only the literal BVP and a positive lower bound for β are supplied. -/
theorem scalar_left_gaussian {β : Set.Ioo (0 : ℝ) 4} {b : ℝ}
    (hb : 0 < b) (hbβ : b ≤ (β : ℝ))
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) :
    ∀ y ≤ -2, U.1 y ≤
      Real.exp (-Real.sqrt (b / 2) * (y ^ 2 - 4) / 2) := by
  let f : ℝ → ℝ := fun x => U.1 (-x)
  let q : ℝ := Real.sqrt (b / 2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith only [hb])
  have hq2 : q ^ 2 = b / 2 := Real.sq_sqrt (by linarith only [hb])
  have hf : ContDiff ℝ 2 f := hU.1.comp (contDiff_id.neg)
  have hs := signs_of_solution hU
  have hbound : ∀ x ≥ (2 : ℝ), 0 ≤ f x ∧ f x ≤ 1 := by
    intro x _hx
    exact ⟨(hs (-x)).1.le, (hs (-x)).2.1.le⟩
  have hcurve : ∀ x ≥ (2 : ℝ), q ^ 2 * x ^ 2 * f x ≤ deriv (deriv f) x := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hx]
    have hx2 : 2 ≤ x ^ 2 := by nlinarith only [hx, sq_nonneg (x - 2)]
    have hglower : Real.sqrt (β : ℝ) * x ≤ U.2 (-x) := by
      have h := affine_remainder_nonneg hU (-x)
      linarith only [h]
    have hgsq : (β : ℝ) * x ^ 2 ≤ U.2 (-x) ^ 2 := by
      calc
        (β : ℝ) * x ^ 2 = (Real.sqrt (β : ℝ) * x) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt β.property.1.le]
        _ ≤ U.2 (-x) ^ 2 :=
          (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hx0) (hs (-x)).2.2.2.1.le).mpr hglower
    have hp1 := mul_nonneg β.property.1.le (sub_nonneg.mpr hx2)
    have hp2 := mul_nonneg (sub_nonneg.mpr hbβ) (sq_nonneg x)
    have hcoef : q ^ 2 * x ^ 2 ≤ U.2 (-x) ^ 2 - (β : ℝ) := by
      rw [hq2]
      nlinarith only [hgsq, hp1, hp2]
    have hmul := mul_nonneg (sub_nonneg.mpr hcoef) (hs (-x)).1.le
    have hcubic := mul_nonneg
      (mul_nonneg β.property.1.le (hs (-x)).1.le) (sq_nonneg (U.1 (-x)))
    rw [show deriv (deriv f) x = deriv (deriv U.1) (-x) from second_deriv_reflect U.1 x,
      hU.2.2.1]
    dsimp only [f]
    nlinarith only [hmul, hcubic]
  have hcomp := CHMOBarrier.le_gaussian_of_bounded_nonneg_curvature
    hq (by norm_num : (0 : ℝ) < 2) hf hbound hcurve
  intro y hy
  have h := hcomp (-y) (by linarith only [hy])
  have hepos := (Real.exp_pos (-q * ((-y) ^ 2 - 2 ^ 2) / 2)).le
  have hfa : f 2 ≤ 1 := (hbound 2 le_rfl).2
  have hle := h.trans (mul_le_mul_of_nonneg_right hfa hepos)
  simpa only [f, q, neg_neg, neg_sq, one_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] using hle

end GiantVortex.InterfaceLeftGaussian

end
