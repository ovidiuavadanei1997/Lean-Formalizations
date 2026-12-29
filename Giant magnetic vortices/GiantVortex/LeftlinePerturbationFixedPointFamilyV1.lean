module

public import GiantVortex.LeftlinePerturbationOperatorV1
public import GiantVortex.LeftlineAffineFixedPointParameterContinuityV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The unique continuous family of actual positive-sign perturbation fixed
points. Numerical smallness is the literal produced Gaussian tail mass. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlinePerturbationFixedPointFamilyV1

open LeftlinePerturbationOperatorV1

/-- Quarter contraction gives actual uniform value bounds for any BCF fixed
point, without a decay, positivity or parameter-continuity premise. -/
theorem affine_one_quarter_bounds {X : ℝ}
    (T : (Ici X →ᵇ ℝ) →L[ℝ] (Ici X →ᵇ ℝ)) (hT : ‖T‖ ≤ (1 / 4 : ℝ))
    (v : Ici X →ᵇ ℝ) (hv : v = 1 + T v) :
    ‖v‖ ≤ (4 / 3 : ℝ) ∧ ‖v - 1‖ ≤ (1 / 3 : ℝ) ∧
      ∀ y : Ici X, (2 / 3 : ℝ) ≤ v y ∧ v y ≤ (4 / 3 : ℝ) := by
  have hone : ‖(1 : Ici X →ᵇ ℝ)‖ ≤ (1 : ℝ) := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro y
    change ‖(1 : ℝ)‖ ≤ 1
    norm_num
  have hb : ‖v‖ ≤ 1 + ‖T‖ * ‖v‖ := by
    calc
      ‖v‖ = ‖1 + T v‖ := congrArg norm hv
      _ ≤ ‖(1 : Ici X →ᵇ ℝ)‖ + ‖T v‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hone (T.le_opNorm v)
  have hmult := mul_le_mul_of_nonneg_right hT (norm_nonneg v)
  have hn : ‖v‖ ≤ (4 / 3 : ℝ) := by linarith only [hb, hmult]
  have heq : v - 1 = T v := (sub_eq_iff_eq_add).2 (hv.trans (add_comm _ _))
  have hd : ‖v - 1‖ ≤ (1 / 3 : ℝ) := by
    calc
      ‖v - 1‖ = ‖T v‖ := congrArg norm heq
      _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
      _ ≤ (1 / 4 : ℝ) * (4 / 3 : ℝ) :=
        mul_le_mul hT hn (norm_nonneg v) (by norm_num)
      _ = _ := by norm_num
  refine ⟨hn, hd, ?_⟩
  intro y
  have hdev : |v y - 1| ≤ (1 / 3 : ℝ) := by
    have hp := ((v - 1).norm_coe_le_norm y).trans hd
    change ‖v y - 1‖ ≤ (1 / 3 : ℝ) at hp
    simpa only [Real.norm_eq_abs] using hp
  exact ⟨by linarith only [(abs_le.mp hdev).1],
    by linarith only [(abs_le.mp hdev).2]⟩

section Family

variable {A : Type*} [MetricSpace A] {κ X Q c : ℝ}
  (ν : A → ℝ) (hν : ∀ a, 0 < ν a)
  (hκ : 1 ≤ κ) (hcut : ∀ a, 2 * ν a ≤ κ ^ 2) (hX : κ ≤ X)
  (D : A → C(Iic (-κ), ℝ))
  (hD : Continuous (fun p : A × Iic (-κ) => D p.1 p.2))
  (hcomp : ∀ (a : A) (z : Iic (-κ)),
    (5 / 7 : ℝ) * PrivateWeberModelKernel.weight (ν a) z ≤ D a z ∧
    0 < D a z ∧ D a z ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight (ν a) z)
  (q : A → C(Iic (-X), ℝ))
  (hq : Continuous (fun p : A × Iic (-X) => q p.1 p.2))
  (hgauss : ∀ (a : A) (z : Iic (-X)), |q a z| ≤ Q * exp (-c * (z : ℝ) ^ 2))
  (hc : 0 < c)

theorem existsUnique_continuous_perturbation_family
    (hQ : 0 ≤ Q) (hsmall : 16 * Q * PrivateGaussianMoments.zeroth 0 c X ≤ (1 / 4 : ℝ)) :
    ∃! v : A → (Ici X →ᵇ ℝ), Continuous v ∧
      (∀ a : A, v a = 1 +
        perturbationOperator ν hν hκ hcut hX D hD hcomp q hq hgauss hc a (v a)) ∧
      (∀ a : A, ‖v a‖ ≤ (4 / 3 : ℝ) ∧ ‖v a - 1‖ ≤ (1 / 3 : ℝ) ∧
        ∀ y : Ici X, (2 / 3 : ℝ) ≤ v a y ∧ v a y ≤ (4 / 3 : ℝ)) ∧
      (∀ (a : A) (F : Ici X →ᵇ ℝ), F = 1 +
        perturbationOperator ν hν hκ hcut hX D hD hcomp q hq hgauss hc a F → F = v a) := by
  let T : A → ((Ici X →ᵇ ℝ) →L[ℝ] (Ici X →ᵇ ℝ)) :=
    fun a => perturbationOperator ν hν hκ hcut hX D hD hcomp q hq hgauss hc a
  have hquarter (a : A) : ‖T a‖ ≤ (1 / 4 : ℝ) :=
    (norm_perturbationOperator_le ν hν hκ hcut hX D hD hcomp q hq hgauss hc hQ a).trans hsmall
  have hhalf (a : A) : ‖T a‖ ≤ (1 / 2 : ℝ) := (hquarter a).trans (by norm_num)
  obtain ⟨v, hv, hunique⟩ :=
    AffineFixedPointParameterContinuity.existsUnique_continuous_affine_fixedPoints T
      (continuous_perturbationOperator ν hν hκ hcut hX D hD hcomp q hq hgauss hc)
      hhalf (fun _ : A => (1 : Ici X →ᵇ ℝ)) continuous_const
  refine ⟨v, ⟨hv.2, hv.1, ?_, ?_⟩, ?_⟩
  · intro a
    exact affine_one_quarter_bounds (T a) (hquarter a) (v a) (hv.1 a)
  · intro a F hF
    have hz : ‖F - v a‖ ≤ 0 := by
      simpa only [sub_self, norm_zero, zero_mul, zero_add, mul_zero] using
        LinearAffineFixedPoint.norm_sub_affine_fixedPoints_le
          (T a) (T a) 1 1 F (v a) (hhalf a) hF (hv.1 a)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
  · intro z hz
    exact hunique z ⟨hz.2.1, hz.1⟩

end Family

end GiantVortex.LeftlinePerturbationFixedPointFamilyV1

end
