module

public import GiantVortex.LeftlinePerturbationNormalizationV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! One actual Gaussian-tail cutoff precedes all parameters, after which the
literal perturbation integral has a unique continuous normalized ratio family.
The actual D and q family inputs have separate source producers. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineCommonPerturbationFamilyV1

open WeberActualModelKernel LeftlinePerturbationGaussianRowsV1
open LeftlinePerturbationOperatorV1 LeftlinePerturbationFixedPointFamilyV1
open LeftlinePerturbationNormalizationV1

/-- A common cutoff and normalized continuous family are produced from
joint actual families and a common Gaussian bound, without an operator,
fixed-point, small-mass or normalization premise. -/
theorem exists_common_continuous_normalized_perturbation_family
    {A : Type*} [MetricSpace A] {κ Q c : ℝ}
    (ν : A → ℝ) (hν : ∀ a, 0 < ν a)
    (hκ : 1 ≤ κ) (hcut : ∀ a, 2 * ν a ≤ κ ^ 2)
    (D : A → C(Iic (-κ), ℝ))
    (hD : Continuous (fun p : A × Iic (-κ) => D p.1 p.2))
    (hcomp : ∀ (a : A) (z : Iic (-κ)),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight (ν a) z ≤ D a z ∧
      0 < D a z ∧ D a z ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight (ν a) z)
    (q : A → ℝ → ℝ) (hq : Continuous (fun p : A × ℝ => q p.1 p.2))
    (hQ : 0 ≤ Q) (hc : 0 < c)
    (hgauss : ∀ (a : A) (z : ℝ), z ≤ -2 → |q a z| ≤ Q * exp (-c * z ^ 2))
    (Xmin : ℝ) :
    ∃ X : ℝ, 2 ≤ X ∧ κ ≤ X ∧ Xmin ≤ X ∧
      ∃ v : A → (Ici X →ᵇ ℝ), Continuous v ∧
        (∀ (a : A) (y : Ici X), v a y = 1 +
          ∫ t : ℝ in Ici 0,
            kernel (D a) (-(y : ℝ)) (-(X + t)) * q a (-(X + t)) *
              v a (projIci X (X + t))) ∧
        (∀ a : A, ‖v a‖ ≤ (4 / 3 : ℝ) ∧ ‖v a - 1‖ ≤ (1 / 3 : ℝ) ∧
          (∀ y : Ici X, (2 / 3 : ℝ) ≤ v a y ∧ v a y ≤ (4 / 3 : ℝ)) ∧
          Tendsto (fun r : ℝ => v a (projIci X r)) atTop (𝓝 (1 : ℝ))) ∧
        (∀ (a : A) (F : Ici X →ᵇ ℝ),
          (∀ y : Ici X, F y = 1 +
            ∫ t : ℝ in Ici 0,
              kernel (D a) (-(y : ℝ)) (-(X + t)) * q a (-(X + t)) *
                F (projIci X (X + t))) → F = v a) := by
  obtain ⟨X, _hXone, hfloor, _hactualL1, hmass⟩ :=
    exists_small_gaussian_majorant Q c (max 2 (max κ Xmin)) (1 / 4) hc (by norm_num)
  have htwo : 2 ≤ X := (le_max_left _ _).trans hfloor
  have hκX : κ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hfloor)
  have hmin : Xmin ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hfloor)
  have hsmall : 16 * Q * PrivateGaussianMoments.zeroth 0 c X ≤ (1 / 4 : ℝ) := by
    rw [gaussian_majorant_mass] at hmass
    exact hmass.le
  have hqa (a : A) : Continuous (q a) := hq.comp (continuous_const.prodMk continuous_id)
  let qt : A → C(Iic (-X), ℝ) := fun a =>
    ⟨fun z => q a z, (hqa a).comp continuous_subtype_val⟩
  have hqt : Continuous (fun p : A × Iic (-X) => qt p.1 p.2) :=
    hq.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hgt (a : A) (z : Iic (-X)) : |qt a z| ≤ Q * exp (-c * (z : ℝ) ^ 2) :=
    hgauss a z (z.property.trans (neg_le_neg htwo))
  let T : A → ((Ici X →ᵇ ℝ) →L[ℝ] (Ici X →ᵇ ℝ)) := fun a =>
    perturbationOperator ν hν hκ hcut hκX D hD hcomp qt hqt hgt hc a
  have hformula (a : A) (F : Ici X →ᵇ ℝ) (y : Ici X) : T a F y =
      ∫ t : ℝ in Ici 0,
        kernel (D a) (-(y : ℝ)) (-(X + t)) * q a (-(X + t)) *
          F (projIci X (X + t)) := by
    rw [show T a F y = perturbationOperator ν hν hκ hcut hκX D hD hcomp qt hqt hgt hc a F y from rfl,
      perturbationOperator_apply]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    dsimp only
    have hp := congrArg Subtype.val (projIci_of_mem (a := (0 : ℝ)) (x := t) ht)
    rw [hp]
    have hs : -(X + t) ≤ -X := neg_le_neg (le_add_of_nonneg_right ht)
    rw [shiftedPerturbationRow, clamp_apply (qt a) hs]
    rfl
  obtain ⟨v, hv, _huniq⟩ := existsUnique_continuous_perturbation_family
    ν hν hκ hcut hκX D hD hcomp qt hqt hgt hc hQ hsmall
  refine ⟨X, htwo, hκX, hmin, v, hv.1, ?_, ?_, ?_⟩
  · intro a y
    have he := congrArg (fun F : Ici X →ᵇ ℝ => F y) (hv.2.1 a)
    change v a y = 1 + T a (v a) y at he
    rw [hformula] at he
    exact he
  · intro a
    have hn := hv.2.2.1 a
    exact ⟨hn.1, hn.2.1, hn.2.2,
      perturbation_fixedPoint_tendsto_one ν hν hκ hcut hκX D hD hcomp qt hqt hgt hc a
        (v a) (hv.2.1 a)⟩
  · intro a F hF
    apply hv.2.2.2 a F
    apply BoundedContinuousFunction.ext
    intro y
    have ht := hformula a F y
    change T a F y = _ at ht
    change F y = 1 + T a F y
    rw [ht]
    exact hF y

end GiantVortex.LeftlineCommonPerturbationFamilyV1

end
