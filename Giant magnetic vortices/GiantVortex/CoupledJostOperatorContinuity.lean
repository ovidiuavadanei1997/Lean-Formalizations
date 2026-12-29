module

public import GiantVortex.ExponentialKernelContinuity
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Operator-norm continuity of the existing coupled Jost integral operator
on one fixed BCF space, from actual rate/coefficient continuity and the
derived common row majorant. No parameter compactness is assumed. -/

public section

open MeasureTheory Set Filter
open scoped BigOperators BoundedContinuousFunction Topology

namespace GiantVortex.CoupledJostOperatorContinuity

open CoupledJostKernel ExponentialKernelContinuity

variable {A : Type*} [MetricSpace A] {Y : ℝ}

/-- Continuity of the actual typed sinh kernel follows from the individual
continuous masses/weights and the jointly continuous actual coefficients. -/
theorem continuous_sinhKernel (d : A → CoupledJostOperator.Data Y)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hr : ∀ i : Fin 2, Continuous (fun a => (d a).r i))
    (hQ : ∀ i k : Fin 2,
      Continuous (fun z : A × Ici Y => (d z.1).Q i k z.2))
    (i k : Fin 2) :
    Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) =>
      sinhKernel (d z.1) i k z.2.1 z.2.2) := by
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
    (Real.sinh ((d z.1).m i * (z.2.2 : ℝ)) / (d z.1).m i *
      Real.exp (-(d z.1).r i * (z.2.2 : ℝ))) *
      ((d z.1).Q i k ⟨(z.2.1 : ℝ) + (z.2.2 : ℝ),
        le_trans z.2.1.property (le_add_of_nonneg_right z.2.2.property)⟩ *
        Real.exp (((d z.1).r i - (d z.1).r k) * ((z.2.1 : ℝ) + (z.2.2 : ℝ)))))
  exact (((Real.continuous_sinh.comp (hm'.mul ht)).div hm' (fun z => ne_of_gt ((d z.1).rate_pos i))).mul
    (hri.neg.mul ht).rexp).mul (hq.mul (((hri.sub hrk).mul (hy.add ht)).rexp))

/-- Any actual uniform L1 row bound controls the difference of the existing
operators. The representation and convergence are produced by Stage 1. -/
theorem norm_operator_sub_le {ε : ℝ} (d e : CoupledJostOperator.Data Y)
    (hε : 0 ≤ ε)
    (hRow : ∀ (y : Ici Y) (i : Fin 2),
      IntegrableOn (fun t : ℝ =>
        ∑ k : Fin 2, |sinhKernel d i k y (projIci 0 t) -
          sinhKernel e i k y (projIci 0 t)|) (Ici 0) ∧
      (∫ t : ℝ in Ici 0,
        ∑ k : Fin 2, |sinhKernel d i k y (projIci 0 t) -
          sinhKernel e i k y (projIci 0 t)|) ≤ ε) :
    ‖CoupledJostOperator.operator d - CoupledJostOperator.operator e‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro F
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε (norm_nonneg F))).mpr
  intro y
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hε (norm_nonneg F))).mpr
  intro i
  let H := fun d : CoupledJostOperator.Data Y => fun t : ℝ =>
    ∑ k : Fin 2, sinhKernel d i k y (projIci 0 t) * F (projIci Y ((y : ℝ) + t)) k
  let G : ℝ → ℝ := fun t => ∑ k : Fin 2,
    |sinhKernel d i k y (projIci 0 t) - sinhKernel e i k y (projIci 0 t)|
  have hd : IntegrableOn (H d) (Ici 0) ∧
      CoupledJostOperator.operator d F y i = ∫ t : ℝ in Ici 0, H d t :=
    operator_kernel_formula d F y i
  have he : IntegrableOn (H e) (Ici 0) ∧
      CoupledJostOperator.operator e F y i = ∫ t : ℝ in Ici 0, H e t :=
    operator_kernel_formula e F y i
  have hF (t : ℝ) (k : Fin 2) : |F (projIci Y ((y : ℝ) + t)) k| ≤ ‖F‖ := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (F (projIci Y ((y : ℝ) + t))) k).trans
        (F.norm_coe_le_norm (projIci Y ((y : ℝ) + t)))
  have hNorm (t : ℝ) : |H d t - H e t| ≤ G t * ‖F‖ := by
    dsimp only [H, G]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    calc
      _ ≤ ∑ k : Fin 2,
          |sinhKernel d i k y (projIci 0 t) * F (projIci Y ((y : ℝ) + t)) k -
            sinhKernel e i k y (projIci 0 t) * F (projIci Y ((y : ℝ) + t)) k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hF t k) (abs_nonneg _)
  have hIntegral : |∫ t : ℝ in Ici 0, H d t - H e t| ≤
      (∫ t : ℝ in Ici 0, G t) * ‖F‖ := by
    have h := norm_integral_le_of_norm_le (f := fun t : ℝ => H d t - H e t)
      ((hRow y i).1.mul_const ‖F‖)
      (Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using hNorm t))
    simpa only [Real.norm_eq_abs, integral_mul_const] using h
  change |CoupledJostOperator.operator d F y i - CoupledJostOperator.operator e F y i| ≤ ε * ‖F‖
  rw [hd.2, he.2, ← integral_sub hd.1 he.1]
  exact hIntegral.trans (mul_le_mul_of_nonneg_right (hRow y i).2 (norm_nonneg F))

/-- Genuine continuity in the operator norm on the single fixed BCF space.
All coefficient/kernel convergence and both tails are derived in the proof. -/
theorem continuous_operator {σ M mStar : ℝ}
    (d : A → CoupledJostOperator.Data Y)
    (hσ : 0 < σ) (hM : 0 ≤ M) (hmStar : 0 < mStar)
    (hσd : ∀ a : A, (d a).σ = σ) (hMd : ∀ a : A, (d a).M = M)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hr : ∀ i : Fin 2, Continuous (fun a => (d a).r i))
    (hQ : ∀ i k : Fin 2,
      Continuous (fun z : A × Ici Y => (d z.1).Q i k z.2)) :
    Continuous (fun a : A => CoupledJostOperator.operator (d a)) := by
  let K := fun (a : A) (y : Ici Y) (t : Ici (0 : ℝ)) (i k : Fin 2) =>
    sinhKernel (d a) i k y t
  let C : ℝ := M / (2 * mStar)
  have hC : 0 ≤ C := div_nonneg hM (by positivity)
  have hK : ∀ i k : Fin 2,
      Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2 i k) :=
    continuous_sinhKernel d hm hr hQ
  have hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)) (i : Fin 2),
      (∑ k : Fin 2, |K a y t i k|) ≤
        C * Real.exp (-σ * (y : ℝ)) * Real.exp (-σ * (t : ℝ)) := by
    intro a y t i
    simpa only [K, C, hσd a, hMd a] using
      sinh_row_bound (d a) hmStar (hmLower a) i y t
  apply continuous_iff_continuousAt.mpr
  intro b
  change Tendsto (fun a : A => CoupledJostOperator.operator (d a)) (𝓝 b)
    (𝓝 (CoupledJostOperator.operator (d b)))
  apply (Metric.tendsto_nhds
    (u := fun a : A => CoupledJostOperator.operator (d a))
    (a := CoupledJostOperator.operator (d b))).mpr
  intro ε hε
  filter_upwards [eventually_integral_rowDifference_lt K hσ hC hK hBound b
    (ε / 2) (by positivity)] with a ha
  have hOp : ‖CoupledJostOperator.operator (d a) - CoupledJostOperator.operator (d b)‖ ≤ ε / 2 := by
    apply norm_operator_sub_le (d a) (d b) (by positivity)
    intro y i
    exact ⟨integrableOn_rowDifference K hσ hC hK hBound a b y i, (ha y i).le⟩
  rw [dist_eq_norm (CoupledJostOperator.operator (d a)) (CoupledJostOperator.operator (d b))]
  exact hOp.trans_lt (by linarith)

end GiantVortex.CoupledJostOperatorContinuity

end
