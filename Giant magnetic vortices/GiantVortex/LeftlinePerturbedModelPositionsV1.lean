module

public import GiantVortex.LeftlineCommonPerturbationFamilyV1
public import GiantVortex.LeftlinePerturbationReflectionV1
public import GiantVortex.LeftlinePerturbationODEReconstructionV1
public import GiantVortex.PrivateWeberRawUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual perturbed model positions on one common ray. The Gaussian bound
produces weighted L1 before reflection and ODE reconstruction; no derivative
or normalization of an unknown perturbation ratio is assumed. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PerturbedModelPositions

open WeberActualModelKernel PrivateWeberModelKernel
open LeftlineCommonPerturbationFamilyV1

theorem gaussian_weighted_integrable {X Q c : ℝ}
    (hc : 0 < c) (q : C(Iic (-X), ℝ))
    (hgauss : ∀ z : Iic (-X), |q z| ≤ Q * exp (-c * (z : ℝ) ^ 2)) :
    IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)) := by
  have hmajor : IntegrableOn (fun t : ℝ => Q * exp (-c * t ^ 2)) (Iic (-X)) :=
    ((integrable_exp_neg_mul_sq hc).const_mul Q).integrableOn
  have hcont : Continuous (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) :=
    PrivateWeightedVolterra.weight_continuous.mul (clamp_continuous q).abs
  apply hmajor.mono' hcont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have hw0 : 0 ≤ (sqrt (1 + t ^ 2))⁻¹ := inv_nonneg.mpr (sqrt_nonneg _)
  have hw1 : (sqrt (1 + t ^ 2))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact Real.one_le_sqrt.mpr (by linarith only [sq_nonneg t])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (abs_nonneg _)), clamp_apply q ht]
  calc
    (sqrt (1 + t ^ 2))⁻¹ * |q ⟨t, ht⟩| ≤ |q ⟨t, ht⟩| :=
      mul_le_of_le_one_left (abs_nonneg _) hw1
    _ ≤ _ := hgauss ⟨t, ht⟩

theorem exists_common_positions_with_actual_velocity
    {A : Type*} [MetricSpace A] {κ Q c : ℝ}
    (ν : A → ℝ) (hν : ∀ a, 0 < ν a)
    (hκ : 1 ≤ κ) (hcut : ∀ a, 2 * ν a ≤ κ ^ 2)
    (D0 : A → C(Iic (-κ), ℝ))
    (hD0 : Continuous (fun p : A × Iic (-κ) => D0 p.1 p.2))
    (hcomp : ∀ (a : A) (z : Iic (-κ)),
      (5 / 7 : ℝ) * weight (ν a) z ≤ D0 a z ∧
      0 < D0 a z ∧ D0 a z ≤ (9 / 7 : ℝ) * weight (ν a) z)
    (hbase : ∀ a : A, ∃ E0 : C(Iic (-κ), ℝ),
      (∀ x : Iic (-κ),
        HasDerivWithinAt (clamp (D0 a)) (E0 x) (Iic (-κ)) (x : ℝ) ∧
        HasDerivWithinAt (clamp E0)
          (((x : ℝ) ^ 2 / 4 - ν a / 2) * D0 a x) (Iic (-κ)) (x : ℝ)) ∧
      Tendsto (fun x : Iic (-κ) => D0 a x / weight (ν a) x)
        (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)))
    (q : A → ℝ → ℝ) (hq : Continuous (fun p : A × ℝ => q p.1 p.2))
    (hQ : 0 ≤ Q) (hc : 0 < c)
    (hgauss : ∀ (a : A) (z : ℝ), z ≤ -2 → |q a z| ≤ Q * exp (-c * z ^ 2))
    (Xmin : ℝ) :
    ∃ X : ℝ, 2 ≤ X ∧ κ ≤ X ∧ Xmin ≤ X ∧
      ∃ Dp : A → C(Iic (-X), ℝ),
        Continuous (fun p : A × Iic (-X) => Dp p.1 p.2) ∧
        ∀ a : A,
          (∃ Ep : C(Iic (-X), ℝ), ∀ x : Iic (-X),
            HasDerivWithinAt (clamp (Dp a)) (Ep x) (Iic (-X)) (x : ℝ) ∧
            HasDerivWithinAt (clamp Ep)
              (((x : ℝ) ^ 2 / 4 - ν a / 2 + q a x) * Dp a x) (Iic (-X)) (x : ℝ)) ∧
          Tendsto (fun x : Iic (-X) => Dp a x / weight (ν a) x)
            (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) ∧
          (∀ x : Iic (-X), 0 < Dp a x ∧
            (10 / 21 : ℝ) * weight (ν a) x ≤ Dp a x ∧
            Dp a x ≤ (12 / 7 : ℝ) * weight (ν a) x) := by
  obtain ⟨X, htwo, hκX, hmin, v, hv, hveq, hvbounds, _⟩ :=
    exists_common_continuous_normalized_perturbation_family
      ν hν hκ hcut D0 hD0 hcomp q hq hQ hc hgauss Xmin
  have hXpos : 0 < X := (by norm_num : (0 : ℝ) < 2).trans_le htwo
  let flip : Iic (-X) → Ici X := fun x =>
    ⟨-(x : ℝ), by change X ≤ -(x : ℝ); simpa only [neg_neg] using neg_le_neg x.property⟩
  have hflip : Continuous flip := continuous_subtype_val.neg.subtype_mk _
  have hd : Continuous (fun p : A × Iic (-X) => clamp (D0 p.1) (p.2 : ℝ)) :=
    (ActualKernelParameterContinuity.clamp_family_joint_continuous D0 hD0).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hvv : Continuous (fun p : A × Iic (-X) => v p.1 (flip p.2)) :=
    continuous_eval.comp ((hv.comp continuous_fst).prodMk (hflip.comp continuous_snd))
  have hposition := hd.mul hvv
  let Dp : A → C(Iic (-X), ℝ) := fun a =>
    ⟨fun x => clamp (D0 a) (x : ℝ) * v a (flip x),
      hposition.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨X, htwo, hκX, hmin, Dp, hposition, ?_⟩
  intro a
  obtain ⟨E0, hDE0, hnorm0⟩ := hbase a
  let qt : C(Iic (-X), ℝ) :=
    ⟨fun x => q a x, (hq.comp (continuous_const.prodMk continuous_id)).comp continuous_subtype_val⟩
  have hgt (z : Iic (-X)) : |qt z| ≤ Q * exp (-c * (z : ℝ) ^ 2) :=
    hgauss a z (z.property.trans (neg_le_neg htwo))
  have hqL1 := gaussian_weighted_integrable hc qt hgt
  obtain ⟨w, hw, _, _, hwlimit⟩ := PerturbationReflection.exists_reflected_bcf (v a)
  have hveqC (r : Ici X) : v a r = 1 +
      ∫ t : ℝ in Ici 0, WeberActualModelKernel.kernel (D0 a) (-(r : ℝ)) (-(X + t)) *
        clamp qt (-(X + t)) * v a (projIci X (X + t)) := by
    rw [hveq a r]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    dsimp only
    have hs : -(X + t) ≤ -X := neg_le_neg (le_add_of_nonneg_right ht)
    rw [clamp_apply qt hs]
    rfl
  have hweq := PerturbationReflection.negative_fixedPoint_of_positive
    (hν a) hκ (hcut a) hκX (D0 a) (hcomp a) qt hqL1 (v a) w hw hveqC
  obtain ⟨U, hU, hjets⟩ := PerturbationODEReconstruction.exists_state_of_actual_fixedPoint
    (hν a) hκ (hcut a) hκX (D0 a) E0 hDE0 (hcomp a) qt hqL1 w hweq
  have heq (x : Iic (-X)) : Dp a x = (U x).1 := by
    rw [(hU x).1, hw]
    rfl
  let Ep : C(Iic (-X), ℝ) := ⟨fun x => (U x).2, U.continuous.snd⟩
  have hfun : clamp (Dp a) =
      (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1) :=
    funext (fun t => heq _)
  refine ⟨⟨Ep, ?_⟩, ?_, ?_⟩
  · intro x
    rw [hfun, heq]
    exact hjets x
  · have hamb := PrivateWeberRawUniqueness.normalization_to_ambient
      (fun x : Iic (-κ) => D0 a x) (weight (ν a)) hnorm0
    have hbaseLimit : Tendsto (fun x : Iic (-X) =>
        clamp (D0 a) (x : ℝ) / weight (ν a) x)
        (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) :=
      hamb.comp tendsto_comap
    have hwlim := hwlimit 1 (hvbounds a).2.2.2
    have hprod := hbaseLimit.mul hwlim
    simp only [one_mul] at hprod
    apply hprod.congr
    intro x
    rw [hw]
    change (clamp (D0 a) (x : ℝ) / weight (ν a) x) * v a (flip x) =
      (clamp (D0 a) (x : ℝ) * v a (flip x)) / weight (ν a) x
    ring
  · intro x
    have hxκ : (x : ℝ) ≤ -κ := x.property.trans (neg_le_neg hκX)
    have hdc : (5 / 7 : ℝ) * weight (ν a) x ≤ clamp (D0 a) (x : ℝ) ∧
        0 < clamp (D0 a) (x : ℝ) ∧
        clamp (D0 a) (x : ℝ) ≤ (9 / 7 : ℝ) * weight (ν a) x := by
      simpa only [clamp_apply (D0 a) hxκ] using hcomp a ⟨(x : ℝ), hxκ⟩
    have hvr := (hvbounds a).2.2.1 (flip x)
    have hwp : 0 < weight (ν a) x :=
      weight_pos _ (x.property.trans_lt (neg_neg_of_pos hXpos))
    change 0 < clamp (D0 a) (x : ℝ) * v a (flip x) ∧
      (10 / 21 : ℝ) * weight (ν a) x ≤ clamp (D0 a) (x : ℝ) * v a (flip x) ∧
      clamp (D0 a) (x : ℝ) * v a (flip x) ≤ (12 / 7 : ℝ) * weight (ν a) x
    refine ⟨mul_pos hdc.2.1 ((by norm_num : (0 : ℝ) < 2 / 3).trans_le hvr.1), ?_, ?_⟩
    · calc
        (10 / 21 : ℝ) * weight (ν a) x = ((5 / 7 : ℝ) * weight (ν a) x) * (2 / 3) := by ring
        _ ≤ _ := mul_le_mul hdc.1 hvr.1 (by norm_num) hdc.2.1.le
    · calc
        clamp (D0 a) (x : ℝ) * v a (flip x) ≤
            ((9 / 7 : ℝ) * weight (ν a) x) * (4 / 3) :=
          mul_le_mul hdc.2.2 hvr.2 ((by norm_num : (0 : ℝ) ≤ 2 / 3).trans hvr.1)
            (mul_nonneg (by norm_num) hwp.le)
        _ = _ := by ring

end GiantVortex.PerturbedModelPositions

end
