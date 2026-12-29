module

public import GiantVortex.CoupledJostFixedPointContinuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint continuity of the actual normalized cosh integrals. The raw
fixed-point family's norm and continuity are produced internally. -/

public section

open MeasureTheory Set Filter
open scoped BigOperators BoundedContinuousFunction Topology

namespace GiantVortex.CoupledJostCoshContinuity

open CoupledJostKernel CoupledJostModeFixedPoint CoupledJostFixedPointContinuity

variable {A : Type*} [MetricSpace A] {Y : ℝ}

private theorem continuous_retraction (c : ℝ) : Continuous (projIci c : ℝ → Ici c) :=
  (continuous_const.max continuous_id).subtype_mk (fun s => le_max_left c s)

/-- The actual cosh kernel is jointly continuous on its entire typed carrier. -/
theorem continuous_coshKernel (d : A → CoupledJostOperator.Data Y)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hr : ∀ i : Fin 2, Continuous (fun a => (d a).r i))
    (hQ : ∀ i k : Fin 2, Continuous (fun z : A × Ici Y => (d z.1).Q i k z.2))
    (i k : Fin 2) :
    Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) =>
      coshKernel (d z.1) i k z.2.1 z.2.2) := by
  have hm' := (hm i).comp
    (continuous_fst : Continuous (Prod.fst : A × (Ici Y × Ici (0 : ℝ)) → A))
  have hri := (hr i).comp
    (continuous_fst : Continuous (Prod.fst : A × (Ici Y × Ici (0 : ℝ)) → A))
  have hrk := (hr k).comp
    (continuous_fst : Continuous (Prod.fst : A × (Ici Y × Ici (0 : ℝ)) → A))
  have hy : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => (z.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have ht : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => (z.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hs : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) =>
      (⟨(z.2.1 : ℝ) + (z.2.2 : ℝ),
        le_trans z.2.1.property (le_add_of_nonneg_right z.2.2.property)⟩ : Ici Y)) :=
    (hy.add ht).subtype_mk _
  have hq := (hQ i k).comp (continuous_fst.prodMk hs)
  change Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) =>
    (Real.cosh ((d z.1).m i * (z.2.2 : ℝ)) *
      Real.exp (-(d z.1).r i * (z.2.2 : ℝ))) *
      ((d z.1).Q i k ⟨(z.2.1 : ℝ) + (z.2.2 : ℝ),
        le_trans z.2.1.property (le_add_of_nonneg_right z.2.2.property)⟩ *
        Real.exp (((d z.1).r i - (d z.1).r k) * ((z.2.1 : ℝ) + (z.2.2 : ℝ)))))
  exact ((Real.continuous_cosh.comp (hm'.mul ht)).mul
    (hri.neg.mul ht).rexp).mul (hq.mul (((hri.sub hrk).mul (hy.add ht)).rexp))

/-- Normalization first gives a genuine common exponential majorant even
at negative cutoff and with no upper mass bound. DCT is applied jointly to
the parameter and ray point, on this same actual raw fixed-point family. -/
theorem continuous_normalized_cosh_integral {σ M mStar : ℝ}
    (d : A → CoupledJostOperator.Data Y) (j : Fin 2)
    (F : A → (Ici Y →ᵇ (Fin 2 → ℝ)))
    (hL : ∀ a : A, ‖CoupledJostOperator.operator (d a)‖ ≤ (1 / 2 : ℝ))
    (hFix : ∀ a : A, F a = homogeneous Y j + CoupledJostOperator.operator (d a) (F a))
    (hσ : 0 < σ) (hM : 0 ≤ M) (hmStar : 0 < mStar)
    (hσd : ∀ a : A, (d a).σ = σ) (hMd : ∀ a : A, (d a).M = M)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hr : ∀ i : Fin 2, Continuous (fun a => (d a).r i))
    (hQ : ∀ i k : Fin 2, Continuous (fun z : A × Ici Y => (d z.1).Q i k z.2))
    (i : Fin 2) :
    Continuous (fun z : A × Ici Y => ∫ t : ℝ in Ici 0,
      ∑ k : Fin 2, coshKernel (d z.1) i k z.2 (projIci 0 t) *
        F z.1 (projIci Y ((z.2 : ℝ) + t)) k) := by
  let H : (A × Ici Y) → ℝ → ℝ := fun z t =>
    ∑ k : Fin 2, coshKernel (d z.1) i k z.2 (projIci 0 t) *
      F z.1 (projIci Y ((z.2 : ℝ) + t)) k
  have hF := continuous_family d j F hL hFix hσ hM hmStar hσd hMd hmLower hm hr hQ
  have hn := norm_family_le_two d j F hL hFix
  have hJoint (t : ℝ) : Continuous (fun z : A × Ici Y => H z t) := by
    unfold H
    apply continuous_finsetSum
    intro k _
    have hk : Continuous (fun z : A × Ici Y =>
        coshKernel (d z.1) i k z.2 (projIci 0 t)) :=
      (continuous_coshKernel d hm hr hQ i k).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    have hs : Continuous (fun z : A × Ici Y => projIci Y ((z.2 : ℝ) + t)) :=
      (continuous_retraction Y).comp
        ((continuous_subtype_val.comp continuous_snd).add continuous_const)
    have hEval : Continuous (fun z : A × Ici Y => F z.1 (projIci Y ((z.2 : ℝ) + t))) :=
      continuous_eval.comp ((hF.comp continuous_fst).prodMk hs)
    exact hk.mul ((continuous_apply k).comp hEval)
  have hTime (z : A × Ici Y) : Continuous (H z) := by
    unfold H
    apply continuous_finsetSum
    intro k _
    have hk : Continuous (fun t : ℝ =>
        coshKernel (d z.1) i k z.2 (projIci 0 t)) :=
      (continuous_coshKernel d hm hr hQ i k).comp
      (continuous_const.prodMk (continuous_const.prodMk (continuous_retraction 0)))
    have hs : Continuous (fun t : ℝ => projIci Y ((z.2 : ℝ) + t)) :=
      (continuous_retraction Y).comp (continuous_const.add continuous_id)
    exact hk.mul ((continuous_apply k).comp ((F z.1).continuous.comp hs))
  let B : ℝ → ℝ := fun t => ((2 * M) * Real.exp (-σ * Y)) * Real.exp (-σ * t)
  have hB : ∀ (z : A × Ici Y) (t : ℝ), 0 ≤ t → |H z t| ≤ B t := by
    intro z t ht
    have hproj : projIci 0 t = (⟨t, ht⟩ : Ici (0 : ℝ)) := projIci_of_mem (a := 0) ht
    have hEval (k : Fin 2) : |F z.1 (projIci Y ((z.2 : ℝ) + t)) k| ≤ 2 := by
      have h := (norm_le_pi_norm (F z.1 (projIci Y ((z.2 : ℝ) + t))) k).trans
        ((F z.1).norm_coe_le_norm (projIci Y ((z.2 : ℝ) + t)))
      have h' : |F z.1 (projIci Y ((z.2 : ℝ) + t)) k| ≤ ‖F z.1‖ := by
        simpa only [Real.norm_eq_abs] using h
      exact h'.trans (hn z.1)
    have hRow := cosh_row_bound (d z.1) i z.2 (⟨t, ht⟩ : Ici (0 : ℝ))
    rw [hσd z.1, hMd z.1] at hRow
    have he : Real.exp (-σ * (z.2 : ℝ)) ≤ Real.exp (-σ * Y) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left z.2.property (neg_nonpos.mpr hσ.le))
    calc
      |H z t| ≤ ∑ k : Fin 2, |coshKernel (d z.1) i k z.2 (projIci 0 t) *
          F z.1 (projIci Y ((z.2 : ℝ) + t)) k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 2, |coshKernel (d z.1) i k z.2 (projIci 0 t)| *
          |F z.1 (projIci Y ((z.2 : ℝ) + t)) k| := by simp_rw [abs_mul]
      _ ≤ ∑ k : Fin 2, |coshKernel (d z.1) i k z.2 (projIci 0 t)| * 2 :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hEval k) (abs_nonneg _))
      _ = (∑ k : Fin 2, |coshKernel (d z.1) i k z.2 (projIci 0 t)|) * 2 :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (M * Real.exp (-σ * (z.2 : ℝ)) * Real.exp (-σ * t)) * 2 := by
        rw [hproj]
        exact mul_le_mul_of_nonneg_right hRow (by norm_num)
      _ ≤ (M * Real.exp (-σ * Y) * Real.exp (-σ * t)) * 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hM) (Real.exp_pos _).le)
          (by norm_num)
      _ = B t := by dsimp only [B]; ring
  have hInt : IntegrableOn B (Ici 0) :=
    (CoupledJostKernel.integrableOn_exp_decay_Ici hσ 0).const_mul _
  apply continuous_iff_continuousAt.mpr
  intro z0
  change Tendsto (fun z : A × Ici Y => ∫ t : ℝ in Ici 0, H z t) (𝓝 z0)
    (𝓝 (∫ t : ℝ in Ici 0, H z0 t))
  apply tendsto_integral_filter_of_dominated_convergence B
  · exact Eventually.of_forall (fun z => (hTime z).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro z
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    simpa only [Real.norm_eq_abs] using hB z t ht
  · exact hInt
  · exact Eventually.of_forall (fun t => (hJoint t).continuousAt)

end GiantVortex.CoupledJostCoshContinuity

end
