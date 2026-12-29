module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact rectangles and actual uniform input tails for causal kernels.
The tail hypotheses concern explicit integrals, and row integrability is
retained separately throughout the argument. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.CausalKernelContinuity

variable {A : Type*} [MetricSpace A] {Y : ℝ}

private theorem continuous_retraction (c : ℝ) : Continuous (projIci c : ℝ → Ici c) :=
  (continuous_const.max continuous_id).subtype_mk (fun s => le_max_left c s)

/-- Joint continuity gives one parameter neighborhood on a compact rectangle. -/
theorem eventually_norm_sub_on_rectangle
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (b : A) (R T η : ℝ) (hη : 0 < η) :
    ∀ᶠ a in 𝓝 b, ∀ z ∈ Icc Y R ×ˢ Icc (0 : ℝ) T,
      |K a (projIci Y z.1) (projIci 0 z.2) -
        K b (projIci Y z.1) (projIci 0 z.2)| < η := by
  let q : A → (ℝ × ℝ) → ℝ := fun a z =>
    |K a (projIci Y z.1) (projIci 0 z.2) -
      K b (projIci Y z.1) (projIci 0 z.2)|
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
  have hq : Continuous q.uncurry := ((hK.comp hmA).sub (hK.comp hmB)).abs
  have hRect : IsCompact (Icc Y R ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨v, hv, hsmall⟩ := hRect.mem_uniformity_of_prod
    (s := (univ : Set A)) (f := q) hq.continuousOn (mem_univ b)
    (Metric.dist_mem_uniformity hη)
  have hv' : v ∈ 𝓝 b := by simpa only [nhdsWithin_univ] using hv
  filter_upwards [hv'] with a ha z hz
  have h := hsmall a ha z hz
  change dist (q a z) (q b z) < η at h
  have hzero : q b z = 0 := by simp only [q, sub_self, abs_zero]
  rw [hzero, dist_zero_right, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans_lt h

/-- Causality and a uniform actual input tail produce uniform L1 continuity
of the rows on the entire unbounded output ray. No output-tail premise is used. -/
theorem eventually_integral_norm_sub_lt_of_causal
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (hInt : ∀ (a : A) (y : Ici Y),
      IntegrableOn (fun t : ℝ => K a y (projIci 0 t)) (Ici 0))
    (hCausal : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)),
      (t : ℝ) ≤ (y : ℝ) - Y → K a y t = 0)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧
      ∀ (a : A) (y : Ici Y),
        (∫ t : ℝ in Ici T, |K a y (projIci 0 t)|) < ε)
    (b : A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 b, ∀ y : Ici Y,
      (∫ t : ℝ in Ici 0,
        |K a y (projIci 0 t) - K b y (projIci 0 t)|) < ε := by
  obtain ⟨T, hT, hTsmall⟩ := hTail (ε / 4) (by positivity)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  let η : ℝ := ε / (4 * (T + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηT : η * T < ε / 4 := by
    have hηeq : η * (4 * (T + 1)) = ε := by
      dsimp only [η]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith only [hηeq, hη]
  filter_upwards [eventually_norm_sub_on_rectangle K hK b (Y + T) T η hη] with a ha y
  let g : ℝ → ℝ := fun t => |K a y (projIci 0 t) - K b y (projIci 0 t)|
  have hg : IntegrableOn g (Ici 0) := ((hInt a y).sub (hInt b y)).abs
  have hgT := hg.mono_set (Ici_subset_Ici.mpr hT0)
  have hCompact : ∀ t ∈ Icc (0 : ℝ) T, |g t| ≤ η := by
    intro t ht
    have hprojY : projIci Y (y : ℝ) = y :=
      projIci_of_mem (a := Y) (x := (y : ℝ)) y.property
    by_cases hy : (y : ℝ) ≤ Y + T
    · have h := ha ((y : ℝ), t) ⟨⟨y.property, hy⟩, ht⟩
      rw [hprojY] at h
      simpa only [g, abs_abs] using h.le
    · let tt : Ici (0 : ℝ) := ⟨t, ht.1⟩
      have hproj : projIci 0 t = tt := projIci_of_mem (a := (0 : ℝ)) ht.1
      have htY : (tt : ℝ) ≤ (y : ℝ) - Y := by
        change t ≤ (y : ℝ) - Y
        linarith only [ht.2, lt_of_not_ge hy]
      simpa only [g, hproj, hCausal a y tt htY, hCausal b y tt htY,
        sub_self, abs_zero] using hη.le
  have hFinite : |∫ t : ℝ in 0..T, g t| ≤ η * T := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := T) (C := η) (f := g) (fun t ht => by
        rw [uIoc_of_le hT0] at ht
        simpa only [Real.norm_eq_abs] using hCompact t ⟨ht.1.le, ht.2⟩)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT0] using h
  have hiA := ((hInt a y).mono_set (Ici_subset_Ici.mpr hT0)).abs
  have hiB := ((hInt b y).mono_set (Ici_subset_Ici.mpr hT0)).abs
  have hTailBound : (∫ t : ℝ in Ici T, g t) < ε / 2 := by
    have hle := setIntegral_mono_on hgT (hiA.add hiB) measurableSet_Ici
      (fun t _ => abs_sub (K a y (projIci 0 t)) (K b y (projIci 0 t)))
    simp only [Pi.add_apply] at hle
    rw [integral_add hiA hiB] at hle
    linarith only [hle, hTsmall a y, hTsmall b y]
  have hsplit := intervalIntegral.integral_Ici_sub_Ici' hg hgT
  have hFinite' : (∫ t : ℝ in 0..T, g t) ≤ η * T :=
    (le_abs_self _).trans hFinite
  change (∫ t : ℝ in Ici 0, g t) < ε
  linarith only [hsplit, hFinite', hTailBound, hηT, hε]

end GiantVortex.CausalKernelContinuity

end
