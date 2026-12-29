module

public import GiantVortex.LeftlinePerturbationFixedPointFamilyV1
public import GiantVortex.LeftlineCausalOperatorDecayV1

/-! The actual perturbation ratio tends to one because its causal integral
operator sends every bounded input to zero. No normalization is assumed. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlinePerturbationNormalizationV1

open LeftlinePerturbationOperatorV1 LeftlinePerturbationGaussianRowsV1
open LeftlinePerturbationRowContinuityV1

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

theorem perturbation_fixedPoint_tendsto_one (a : A) (v : Ici X →ᵇ ℝ)
    (hv : v = 1 + perturbationOperator ν hν hκ hcut hX D hD hcomp q hq hgauss hc a v) :
    Tendsto (fun r : ℝ => v (projIci X r)) atTop (𝓝 (1 : ℝ)) := by
  unfold perturbationOperator at hv
  exact CausalOperatorDecay.affine_fixedPoint_tendsto_one
    (fun (a : A) (y : Ici X) (t : Ici (0 : ℝ)) => shiftedPerturbationRow (D a) (q a) y t)
    (shiftedPerturbationRow_joint_continuous D q hD (fun a z => (hcomp a z).2.1) hq)
    (fun t : ℝ => 16 * Q * exp (-c * (X + t) ^ 2))
    (gaussian_majorant_integrable hc)
    (fun a y t => abs_shiftedPerturbationRow_le (hν a) hκ (hcut a) hX
      (D a) (hcomp a) (q a) (hgauss a) y t.property)
    (fun a y t ht => shiftedPerturbationRow_zero_of_le (D a) (q a) y ht) a v hv

end GiantVortex.LeftlinePerturbationNormalizationV1

end
