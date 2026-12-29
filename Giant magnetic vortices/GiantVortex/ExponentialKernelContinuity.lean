module

public import GiantVortex.CoupledJostKernelRepresentation
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact rectangle and two independent exponential tails give uniform
smallness of the actual scalar row integrals. The parameter need not be
locally compact. This module contains no assumed operator continuity. -/

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GiantVortex.ExponentialKernelContinuity

variable {A : Type*} [MetricSpace A] {Y : ℝ}

/-- Literal nonnegative difference of the whole two-entry kernel row. -/
@[expose] noncomputable def rowDifference
    (K : A → Ici Y → Ici (0 : ℝ) → Fin 2 → Fin 2 → ℝ)
    (a b : A) (y : Ici Y) (t : Ici (0 : ℝ)) (i : Fin 2) : ℝ :=
  ∑ k : Fin 2, |K a y t i k - K b y t i k|

omit [MetricSpace A] in
theorem rowDifference_nonneg
    (K : A → Ici Y → Ici (0 : ℝ) → Fin 2 → Fin 2 → ℝ)
    (a b : A) (y : Ici Y) (t : Ici (0 : ℝ)) (i : Fin 2) :
    0 ≤ rowDifference K a b y t i := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private theorem continuous_retraction (c : ℝ) : Continuous (projIci c : ℝ → Ici c) :=
  (continuous_const.max continuous_id).subtype_mk (fun s => le_max_left c s)

private theorem exp_cutoff (D σ ε lower : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ R : ℝ, lower ≤ R ∧ D * Real.exp (-σ * R) < ε := by
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hσ))
  have hlim : Tendsto (fun R : ℝ => D * Real.exp (-σ * R)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using he.const_mul D
  obtain ⟨R, hsmall, hR⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop lower)).exists
  exact ⟨R, hR, hsmall⟩

private theorem integral_le_decay {σ B T : ℝ} {g : ℝ → ℝ}
    (hσ : 0 < σ) (hBound : ∀ t ∈ Ici T, |g t| ≤ B * Real.exp (-σ * t)) :
    |∫ t : ℝ in Ici T, g t| ≤ B * Real.exp (-σ * T) / σ := by
  have hInt := (CoupledJostKernel.integrableOn_exp_decay_Ici hσ T).const_mul B
  have hn : ∀ᵐ t ∂volume.restrict (Ici T), ‖g t‖ ≤ B * Real.exp (-σ * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    simpa only [Real.norm_eq_abs] using hBound t ht
  have h := norm_integral_le_of_norm_le hInt hn
  rw [integral_const_mul, CoupledJostKernel.integral_exp_decay_Ici hσ T] at h
  simpa only [Real.norm_eq_abs, mul_div_assoc] using h

private theorem integral_le_two_regions {σ B η T : ℝ} {g : ℝ → ℝ}
    (hσ : 0 < σ) (hT : 0 ≤ T) (hg : IntegrableOn g (Ici 0))
    (hCompact : ∀ t ∈ Icc 0 T, |g t| ≤ η)
    (hTail : ∀ t ∈ Ici T, |g t| ≤ B * Real.exp (-σ * t)) :
    |∫ t : ℝ in Ici 0, g t| ≤ η * T + B * Real.exp (-σ * T) / σ := by
  have hgT := hg.mono_set (Ici_subset_Ici.mpr hT)
  have hsplit := intervalIntegral.integral_Ici_sub_Ici' hg hgT
  have hCompact' : |∫ t : ℝ in 0..T, g t| ≤ η * T := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := T) (C := η) (f := g) (fun t ht => by
        rw [uIoc_of_le hT] at ht
        simpa only [Real.norm_eq_abs] using hCompact t ⟨ht.1.le, ht.2⟩)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] using h
  have hTail' := integral_le_decay hσ hTail
  calc
    |∫ t : ℝ in Ici 0, g t| =
        |(∫ t : ℝ in 0..T, g t) + ∫ t : ℝ in Ici T, g t| := by
      congr 1
      linarith
    _ ≤ |∫ t : ℝ in 0..T, g t| + |∫ t : ℝ in Ici T, g t| := abs_add_le _ _
    _ ≤ _ := add_le_add hCompact' hTail'

omit [MetricSpace A] in
/-- The common row majorant also controls the actual row difference. -/
theorem rowDifference_bound {σ C : ℝ}
    (K : A → Ici Y → Ici (0 : ℝ) → Fin 2 → Fin 2 → ℝ)
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)) (i : Fin 2),
      (∑ k : Fin 2, |K a y t i k|) ≤
        C * Real.exp (-σ * (y : ℝ)) * Real.exp (-σ * (t : ℝ)))
    (a b : A) (y : Ici Y) (t : Ici (0 : ℝ)) (i : Fin 2) :
    rowDifference K a b y t i ≤
      (2 * C) * Real.exp (-σ * (y : ℝ)) * Real.exp (-σ * (t : ℝ)) := by
  calc
    rowDifference K a b y t i ≤ ∑ k : Fin 2, (|K a y t i k| + |K b y t i k|) :=
      Finset.sum_le_sum (fun _ _ => abs_sub _ _)
    _ = (∑ k : Fin 2, |K a y t i k|) + ∑ k : Fin 2, |K b y t i k| :=
      Finset.sum_add_distrib
    _ ≤ _ := by linarith [hBound a y t i, hBound b y t i]

/-- Jointly continuous actual kernels and the derived common row majorant
produce genuine integrability of every row-difference realization. -/
theorem integrableOn_rowDifference {σ C : ℝ}
    (K : A → Ici Y → Ici (0 : ℝ) → Fin 2 → Fin 2 → ℝ)
    (hσ : 0 < σ) (_hC : 0 ≤ C)
    (hK : ∀ i k : Fin 2,
      Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2 i k))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)) (i : Fin 2),
      (∑ k : Fin 2, |K a y t i k|) ≤
        C * Real.exp (-σ * (y : ℝ)) * Real.exp (-σ * (t : ℝ)))
    (a b : A) (y : Ici Y) (i : Fin 2) :
    IntegrableOn (fun t : ℝ => rowDifference K a b y (projIci 0 t) i) (Ici 0) := by
  have hc : Continuous (fun t : ℝ => rowDifference K a b y (projIci 0 t) i) := by
    unfold rowDifference
    apply continuous_finsetSum
    intro k _
    exact (((hK i k).comp
      (continuous_const.prodMk (continuous_const.prodMk (continuous_retraction 0)))).sub
      ((hK i k).comp
        (continuous_const.prodMk (continuous_const.prodMk (continuous_retraction 0))))).abs
  have hi := (CoupledJostKernel.integrableOn_exp_decay_Ici hσ 0).const_mul
    ((2 * C) * Real.exp (-σ * (y : ℝ)))
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (rowDifference_nonneg K a b y (projIci 0 t) i)]
  have h := rowDifference_bound K hBound a b y (⟨t, ht⟩ : Ici (0 : ℝ)) i
  simpa only [projIci_of_mem (a := (0 : ℝ)) ht] using h

/-- On a compact real rectangle one parameter neighborhood controls every
row; compactness or local compactness of the parameter carrier is not needed. -/
theorem eventually_rowDifference_on_rectangle
    (K : A → Ici Y → Ici (0 : ℝ) → Fin 2 → Fin 2 → ℝ)
    (hK : ∀ i k : Fin 2,
      Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2 i k))
    (b : A) (R T η : ℝ) (hη : 0 < η) :
    ∀ᶠ a in 𝓝 b, ∀ i : Fin 2, ∀ z ∈ Icc Y R ×ˢ Icc (0 : ℝ) T,
      rowDifference K a b (projIci Y z.1) (projIci 0 z.2) i < η := by
  apply Filter.eventually_all.mpr
  intro i
  let q : A → (ℝ × ℝ) → ℝ := fun a z =>
    rowDifference K a b (projIci Y z.1) (projIci 0 z.2) i
  have hq : Continuous q.uncurry := by
    unfold q rowDifference
    apply continuous_finsetSum
    intro k _
    have hmA : Continuous (fun z : A × (ℝ × ℝ) =>
        (z.1, (projIci Y z.2.1, projIci 0 z.2.2))) :=
      continuous_fst.prodMk
        (((continuous_retraction Y).comp (continuous_fst.comp continuous_snd)).prodMk
          ((continuous_retraction 0).comp (continuous_snd.comp continuous_snd)))
    have hmB : Continuous (fun z : A × (ℝ × ℝ) =>
        (b, (projIci Y z.2.1, projIci 0 z.2.2))) :=
      continuous_const.prodMk
        (((continuous_retraction Y).comp (continuous_fst.comp continuous_snd)).prodMk
          ((continuous_retraction 0).comp (continuous_snd.comp continuous_snd)))
    exact (((hK i k).comp hmA).sub ((hK i k).comp hmB)).abs
  have hRect : IsCompact (Icc Y R ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨v, hv, hsmall⟩ :=
    hRect.mem_uniformity_of_prod
      (s := (univ : Set A)) (f := q) hq.continuousOn (mem_univ b)
      (Metric.dist_mem_uniformity hη)
  have hv' : v ∈ 𝓝 b := by simpa only [nhdsWithin_univ] using hv
  filter_upwards [hv'] with a ha z hz
  have h := hsmall a ha z hz
  change dist (q a z) (q b z) < η at h
  have hzero : q b z = 0 := by simp [q, rowDifference]
  rw [hzero, dist_zero_right, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans_lt h

/-- Two exponential tails are truncated before the parameter neighborhood.
The resulting L1 row bound is uniform on the entire unbounded source ray. -/
theorem eventually_integral_rowDifference_lt {σ C : ℝ}
    (K : A → Ici Y → Ici (0 : ℝ) → Fin 2 → Fin 2 → ℝ)
    (hσ : 0 < σ) (hC : 0 ≤ C)
    (hK : ∀ i k : Fin 2,
      Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2 i k))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)) (i : Fin 2),
      (∑ k : Fin 2, |K a y t i k|) ≤
        C * Real.exp (-σ * (y : ℝ)) * Real.exp (-σ * (t : ℝ)))
    (b : A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 b, ∀ (y : Ici Y) (i : Fin 2),
      (∫ t : ℝ in Ici 0, rowDifference K a b y (projIci 0 t) i) < ε := by
  obtain ⟨R, hR, hRsmall⟩ := exp_cutoff (2 * C / σ) σ (ε / 4) Y hσ (by positivity)
  obtain ⟨T, hT, hTsmall⟩ := exp_cutoff ((2 * C / σ) * Real.exp (-σ * Y))
    σ (ε / 4) 1 hσ (by positivity)
  have hT0 : 0 ≤ T := by linarith
  let η : ℝ := ε / (4 * (T + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηT : η * T < ε / 4 := by
    have hηeq : η * (4 * (T + 1)) = ε := by
      dsimp only [η]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith
  filter_upwards [eventually_rowDifference_on_rectangle K hK b R T η hη] with a ha y i
  let g : ℝ → ℝ := fun t => rowDifference K a b y (projIci 0 t) i
  have hg := integrableOn_rowDifference K hσ hC hK hBound a b y i
  have hFull : ∀ t ∈ Ici (0 : ℝ),
      |g t| ≤ ((2 * C) * Real.exp (-σ * (y : ℝ))) * Real.exp (-σ * t) := by
    intro t ht
    rw [abs_of_nonneg (rowDifference_nonneg K a b y (projIci 0 t) i)]
    have h := rowDifference_bound K hBound a b y (⟨t, ht⟩ : Ici (0 : ℝ)) i
    simpa only [g, projIci_of_mem (a := (0 : ℝ)) ht] using h
  by_cases hy : R ≤ (y : ℝ)
  · have hb := integral_le_decay hσ hFull
    have he : Real.exp (-σ * (y : ℝ)) ≤ Real.exp (-σ * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy (neg_nonpos.mpr hσ.le))
    calc
      (∫ t : ℝ in Ici 0, g t) ≤ |∫ t : ℝ in Ici 0, g t| := le_abs_self _
      _ ≤ ((2 * C) * Real.exp (-σ * (y : ℝ))) * Real.exp (-σ * 0) / σ := hb
      _ ≤ (2 * C / σ) * Real.exp (-σ * R) := by
        simpa only [mul_zero, Real.exp_zero, mul_one, div_mul_eq_mul_div] using
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hσ.le
      _ < ε := hRsmall.trans (by linarith)
  · have hyR : (y : ℝ) ≤ R := le_of_not_ge hy
    have hCompact : ∀ t ∈ Icc (0 : ℝ) T, |g t| ≤ η := by
      intro t ht
      have h := ha i ((y : ℝ), t) ⟨⟨y.property, hyR⟩, ht⟩
      have hprojY : projIci Y (y : ℝ) = y := by
        exact projIci_of_mem (a := Y) (x := (y : ℝ)) y.property
      rw [hprojY] at h
      simpa only [g, abs_of_nonneg (rowDifference_nonneg K a b y (projIci 0 t) i)] using h.le
    have hTail : ∀ t ∈ Ici T,
        |g t| ≤ ((2 * C) * Real.exp (-σ * Y)) * Real.exp (-σ * t) := by
      intro t ht
      have he : Real.exp (-σ * (y : ℝ)) ≤ Real.exp (-σ * Y) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left y.property (neg_nonpos.mpr hσ.le))
      exact (hFull t (le_trans hT0 ht)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (by positivity)) (Real.exp_pos _).le)
    have hb := integral_le_two_regions hσ hT0 hg hCompact hTail
    calc
      (∫ t : ℝ in Ici 0, g t) ≤ |∫ t : ℝ in Ici 0, g t| := le_abs_self _
      _ ≤ η * T + ((2 * C) * Real.exp (-σ * Y)) * Real.exp (-σ * T) / σ := hb
      _ = η * T + ((2 * C / σ) * Real.exp (-σ * Y)) * Real.exp (-σ * T) := by ring
      _ < ε := by linarith

end GiantVortex.ExponentialKernelContinuity

end
