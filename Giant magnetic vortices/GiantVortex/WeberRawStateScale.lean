module

public import GiantVortex.WeberRawQuotientAffine
import Mathlib.Tactic.Ring

/-! Whole-ray full-state scaling from the actual raw quotient affine law.
The factorial estimate, not a small operator norm, eliminates the difference. -/

public section
open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberRawStateScale

open WeberActualModelKernel PrivateWeightedVolterra PrivateRawVolterraTools WeberRawQuotientAffine

theorem eq_smul_of_finite_quotient {ν κ X A : ℝ} (hν : 0 < ν)
    (hκone : 1 ≤ κ) (hcut : 2 * ν ≤ κ ^ 2) (hX : κ ≤ X)
    (D E : C(Iic (-κ), ℝ))
    (hDE : ∀ x : Iic (-κ),
      HasDerivWithinAt (clamp D) (E x) (Iic (-κ)) (x : ℝ) ∧
      HasDerivWithinAt (clamp E) (((x : ℝ) ^ 2 / 4 - ν / 2) * D x)
        (Iic (-κ)) (x : ℝ))
    (hcomp : ∀ y : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y ≤ D y ∧
      0 < D y ∧ D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y)
    (q : C(Iic (-X), ℝ))
    (hq : IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)))
    (w : Iic (-X) →ᵇ ℝ) (U : C(Iic (-X), ℝ × ℝ))
    (hweq : ∀ x : Iic (-X), w x = 1 +
      ∫ t : ℝ in Iic (x : ℝ), kernel D x t * clamp q t * extendBCF w t)
    (hU : rawSolution ν q U)
    (hUpos : ∀ x : Iic (-X), (U x).1 = clamp D x * w x)
    (W : C(Iic (-X), ℝ × ℝ)) (hW : rawSolution ν q W)
    (hA : Tendsto (fun x : Iic (-X) => (W x).1 / clamp D x)
      (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A)) : W = A • U := by
  obtain ⟨f, hfe, _hflux, haf⟩ :=
    exists_bounded_quotient_affine hν hκone hcut hX D E hDE hcomp q hq W hW hA
  have hpos : ∀ y, 0 < D y := fun y => (hcomp y).2.1
  have hbc : -X ≤ -κ := neg_le_neg hX
  have hbK : ∀ x ≤ -X, ∀ t ≤ -X, ‖kernel D x t‖ ≤ 16 * weight t := by
    intro x hx t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg D x t)]
    simpa only [weight, div_eq_mul_inv] using
      kernel_le_weight hν hκone hcut D hcomp (ht.trans hbc) (hx.trans hbc)
  have hfw : f = A • w :=
    eq_smul_of_affine
      (weightedKernel_continuous (kernel D) q (kernel_joint_continuous D hpos))
      (density_continuous q) (fun t _ => density_nonneg q t) (density_integrable q hq)
      (norm_weightedKernel_le (kernel D) q hbK)
      (weightedKernel_eq_zero (kernel D) q (fun _ _ _ ht => kernel_eq_zero_of_lt D ht))
      A f w haf hweq
  apply state_eq_smul_of_position_eq W U (fun x => (hW x).1) (fun x => (hU x).1)
  intro x
  have hfx : f x = A * w x := by
    simpa only [BoundedContinuousFunction.smul_apply, smul_eq_mul] using
      congrArg (fun g : Iic (-X) →ᵇ ℝ => g x) hfw
  have hratio : (W x).1 / clamp D x = A * w x := (hfe x).symm.trans hfx
  rw [hUpos]
  exact ((div_eq_iff (clamp_pos D hpos x).ne').mp hratio).trans (by ring)

end GiantVortex.WeberRawStateScale

end
