module

public import GiantVortex.LeftlineModelRowsV1
import GiantVortex.LeftlineCausalKernelContinuityV1

/-! Actual uniform L1 row continuity for the source's unweighted model kernel.
All conditional inputs to the generic causal truncation theorem are produced
from the literal model and the numerical common-cutoff premises. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.LeftlineModelRowParameterContinuityV1

open LeftlineModelRowsV1

private theorem proj_zero_val {t : ℝ} (ht : 0 ≤ t) :
    (projIci (0 : ℝ) t : ℝ) = t :=
  congrArg Subtype.val (projIci_of_mem (a := (0 : ℝ)) (x := t) ht)

/-- The literal model rows vary in L1 uniformly over the full unbounded output
ray, with one fixed carrier and no assumed operator/row convergence. -/
theorem eventually_integral_model_row_difference_lt {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (ν₀ : Icc νlo νhi) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (ν : Icc νlo νhi) in 𝓝 ν₀, ∀ y : Ici Y,
      (∫ t : ℝ in Ici (0 : ℝ),
        |shiftedModelRow ν Y y t - shiftedModelRow ν₀ Y y t|) < ε := by
  let K : Icc νlo νhi → Ici Y → Ici (0 : ℝ) → ℝ :=
    fun ν y t => shiftedModelRow ν Y y (t : ℝ)
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hK : Continuous (fun p : Icc νlo νhi × (Ici Y × Ici (0 : ℝ)) =>
      K p.1 p.2.1 p.2.2) := by
    exact (continuous_shiftedModelRow hYpos).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hInt : ∀ (ν : Icc νlo νhi) (y : Ici Y),
      IntegrableOn (fun t : ℝ => K ν y (projIci 0 t)) (Ici 0) := by
    intro ν y
    apply ((shiftedModelRow_integrable_and_tail hνlo hY hcut ν y).1).congr_fun
      (fun t ht => ?_) measurableSet_Ici
    change shiftedModelRow ν Y y t = shiftedModelRow ν Y y (projIci 0 t : ℝ)
    rw [proj_zero_val ht]
  have hCausal : ∀ (ν : Icc νlo νhi) (y : Ici Y) (t : Ici (0 : ℝ)),
      (t : ℝ) ≤ (y : ℝ) - Y → K ν y t = 0 := by
    intro ν y t ht
    exact shiftedModelRow_zero_of_le y ht
  have hTail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧
      ∀ (ν : Icc νlo νhi) (y : Ici Y),
        (∫ t : ℝ in Ici T, |K ν y (projIci 0 t)|) < ε := by
    intro ε hε
    obtain ⟨T, hT, hsmall⟩ := exists_uniform_model_input_tail hνlo hwindow hY hcut ε hε
    refine ⟨T, hT, ?_⟩
    intro ν y
    calc
      (∫ t : ℝ in Ici T, |K ν y (projIci 0 t)|) =
          ∫ t : ℝ in Ici T, |shiftedModelRow ν Y y t| := by
        apply setIntegral_congr_fun measurableSet_Ici
        intro t ht
        change |shiftedModelRow ν Y y (projIci 0 t : ℝ)| = |shiftedModelRow ν Y y t|
        rw [proj_zero_val (zero_le_one.trans (hT.trans ht))]
      _ < ε := hsmall ν y
  have h := CausalKernelContinuity.eventually_integral_norm_sub_lt_of_causal
    K hK hInt hCausal hTail ν₀ ε hε
  filter_upwards [h] with ν hν y
  calc
    (∫ t : ℝ in Ici (0 : ℝ),
        |shiftedModelRow ν Y y t - shiftedModelRow ν₀ Y y t|) =
        ∫ t : ℝ in Ici (0 : ℝ),
          |K ν y (projIci 0 t) - K ν₀ y (projIci 0 t)| := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro t ht
      change |shiftedModelRow ν Y y t - shiftedModelRow ν₀ Y y t| =
        |shiftedModelRow ν Y y (projIci 0 t : ℝ) -
          shiftedModelRow ν₀ Y y (projIci 0 t : ℝ)|
      rw [proj_zero_val ht]
    _ < ε := hν y

end GiantVortex.LeftlineModelRowParameterContinuityV1

end
