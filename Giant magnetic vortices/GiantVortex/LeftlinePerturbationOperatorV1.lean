module

public import GiantVortex.LeftlinePerturbationRowContinuityV1
public import GiantVortex.LeftlineCausalOperatorContinuityV1
import Mathlib.Tactic.NormNum

/-! The literal positive-sign actual-model perturbation operator on one
parameter-independent reflected bounded-continuous space. All continuity,
row integrability and mass estimates are produced from the actual rows. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlinePerturbationOperatorV1

open LeftlinePerturbationGaussianRowsV1 LeftlinePerturbationRowContinuityV1

section Operator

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

/-- The actual integral, bundled only after the common Gaussian has genuine L1. -/
@[expose] noncomputable def perturbationOperator (a : A) :
    (Ici X →ᵇ ℝ) →L[ℝ] (Ici X →ᵇ ℝ) :=
  CausalOperatorContinuity.causalOperator
    (fun (a : A) (y : Ici X) (t : Ici (0 : ℝ)) => shiftedPerturbationRow (D a) (q a) y t)
    (shiftedPerturbationRow_joint_continuous D q hD (fun a z => (hcomp a z).2.1) hq)
    (fun t : ℝ => 16 * Q * exp (-c * (X + t) ^ 2))
    (gaussian_majorant_integrable hc)
    (fun a y t => abs_shiftedPerturbationRow_le (hν a) hκ (hcut a) hX
      (D a) (hcomp a) (q a) (hgauss a) y t.property) a

theorem perturbationOperator_apply (a : A) (F : Ici X →ᵇ ℝ) (y : Ici X) :
    perturbationOperator ν hν hκ hcut hX D hD hcomp q hq hgauss hc a F y =
      ∫ t : ℝ in Ici 0, shiftedPerturbationRow (D a) (q a) y (projIci 0 t : ℝ) *
        F (projIci X (X + t)) := rfl

/-- The common Gaussian's actual mass is the operator norm bound. -/
theorem norm_perturbationOperator_le (hQ : 0 ≤ Q) (a : A) :
    ‖perturbationOperator ν hν hκ hcut hX D hD hcomp q hq hgauss hc a‖ ≤
      16 * Q * PrivateGaussianMoments.zeroth 0 c X := by
  have hn : ∀ t : ℝ, 0 ≤ 16 * Q * exp (-c * (X + t) ^ 2) := fun t =>
    mul_nonneg (mul_nonneg (by norm_num) hQ) (exp_pos _).le
  have hi := CausalOperatorContinuity.norm_causalOperator_le
    (fun (a : A) (y : Ici X) (t : Ici (0 : ℝ)) => shiftedPerturbationRow (D a) (q a) y t)
    (shiftedPerturbationRow_joint_continuous D q hD (fun a z => (hcomp a z).2.1) hq)
    (fun t : ℝ => 16 * Q * exp (-c * (X + t) ^ 2))
    (gaussian_majorant_integrable hc)
    (fun a y t => abs_shiftedPerturbationRow_le (hν a) hκ (hcut a) hX
      (D a) (hcomp a) (q a) (hgauss a) y t.property) a
  simp only [abs_of_nonneg (hn _)] at hi
  simpa only [perturbationOperator, gaussian_majorant_mass] using hi

/-- Operator-norm parameter continuity is derived from the literal causal
rows and actual Gaussian tails; it is not an analytical premise. -/
theorem continuous_perturbationOperator :
    Continuous (fun a : A =>
      perturbationOperator ν hν hκ hcut hX D hD hcomp q hq hgauss hc a) := by
  unfold perturbationOperator
  apply CausalOperatorContinuity.continuous_causalOperator
  intro a y t ht
  exact shiftedPerturbationRow_zero_of_le (D a) (q a) y ht

end Operator

end GiantVortex.LeftlinePerturbationOperatorV1

end
