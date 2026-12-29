module

public import GiantVortex.LeftlineCausalOperatorContinuityV1
import Mathlib.Tactic.Linarith

/-! Causal operator outputs decay for every bounded continuous input. Actual
product integrability precedes the support split and all integral estimates.
The affine fixed-point normalization is a consequence, not a premise. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CausalOperatorDecay

open CausalOperatorContinuity

variable {A : Type*} [MetricSpace A] {Y : ℝ}

theorem causalOperator_norm_le_input_tail
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)), |K a y t| ≤ w t)
    (hCausal : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)),
      (t : ℝ) ≤ (y : ℝ) - Y → K a y t = 0)
    (a : A) (F : Ici Y →ᵇ ℝ) (y : Ici Y) (T : ℝ)
    (hT : 0 ≤ T) (hTy : T ≤ (y : ℝ) - Y) :
    ‖causalOperator K hK w hw hBound a F y‖ ≤
        (∫ t : ℝ in Ici T, |K a y (projIci 0 t)|) * ‖F‖ ∧
      ‖causalOperator K hK w hw hBound a F y‖ ≤
        (∫ t : ℝ in Ici T, |w t|) * ‖F‖ := by
  have hKa : Continuous (fun z : Ici Y × Ici (0 : ℝ) => K a z.1 z.2) :=
    hK.comp (continuous_const.prodMk continuous_id)
  have hi := KernelBCFOperator.kernel_mul_integrableOn (K a) hKa w hw (hBound a) F y
  have hrow := (row_integrable_and_mass_le K hK w hw hBound a y).1
  have hsubset : Ici T ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr hT
  have hitail := hi.mono_set hsubset
  have hrowtail := hrow.mono_set hsubset
  have hzero : (∫ t : ℝ in Ici 0 \ Ici T,
      K a y (projIci 0 t) * F (projIci Y (Y + t))) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htT : t < T := lt_of_not_ge ht.2
    have hp : projIci (0 : ℝ) t = (⟨t, ht0⟩ : Ici (0 : ℝ)) := projIci_of_mem ht0
    rw [hp, hCausal a y ⟨t, ht0⟩ (htT.le.trans hTy), zero_mul]
  have hsplit := setIntegral_sdiff measurableSet_Ici hi hsubset
  have heq : (∫ t : ℝ in Ici 0,
      K a y (projIci 0 t) * F (projIci Y (Y + t))) =
      ∫ t : ℝ in Ici T, K a y (projIci 0 t) * F (projIci Y (Y + t)) := by
    linarith only [hsplit, hzero]
  have hnorm : ‖causalOperator K hK w hw hBound a F y‖ ≤
      (∫ t : ℝ in Ici T, |K a y (projIci 0 t)|) * ‖F‖ := by
    rw [causalOperator_apply, heq]
    calc
      ‖∫ t : ℝ in Ici T, K a y (projIci 0 t) * F (projIci Y (Y + t))‖ ≤
          ∫ t : ℝ in Ici T, ‖K a y (projIci 0 t) * F (projIci Y (Y + t))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in Ici T, |K a y (projIci 0 t)| * ‖F‖ := by
        apply setIntegral_mono_on hitail.norm (hrowtail.abs.mul_const ‖F‖) measurableSet_Ici
        intro t _
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (abs_nonneg _)
      _ = _ := integral_mul_const _ _
  refine ⟨hnorm, hnorm.trans ?_⟩
  apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg F)
  have hwabs : IntegrableOn (fun t : ℝ => |w t|) (Ici 0) := hw.abs
  apply setIntegral_mono_on hrowtail.abs (hwabs.mono_set hsubset) measurableSet_Ici
  intro t ht
  have ht0 : 0 ≤ t := hT.trans ht
  have hp : projIci (0 : ℝ) t = (⟨t, ht0⟩ : Ici (0 : ℝ)) := projIci_of_mem ht0
  rw [hp]
  exact (hBound a y ⟨t, ht0⟩).trans (le_abs_self _)

theorem causalOperator_tendsto_zero
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)), |K a y t| ≤ w t)
    (hCausal : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)),
      (t : ℝ) ≤ (y : ℝ) - Y → K a y t = 0)
    (a : A) (F : Ici Y →ᵇ ℝ) :
    Tendsto (fun r : ℝ => causalOperator K hK w hw hBound a F (projIci Y r))
      atTop (𝓝 (0 : ℝ)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hn : 0 < ‖F‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg F) zero_lt_one
  obtain ⟨T, hT, htail⟩ := exists_uniform_input_tail K hK w hw hBound
    (ε / (‖F‖ + 1)) (div_pos hε hn)
  refine ⟨Y + T, ?_⟩
  intro r hr
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hyr : r ≤ ((projIci Y r : Ici Y) : ℝ) := le_max_right Y r
  have hTy : T ≤ ((projIci Y r : Ici Y) : ℝ) - Y := by linarith only [hr, hyr]
  have hbound := (causalOperator_norm_le_input_tail K hK w hw hBound hCausal
    a F (projIci Y r) T hT0 hTy).1
  have hmass : 0 ≤ ∫ t : ℝ in Ici T, |K a (projIci Y r) (projIci 0 t)| :=
    integral_nonneg (fun _ => abs_nonneg _)
  rw [dist_eq_norm, sub_zero]
  calc
    ‖causalOperator K hK w hw hBound a F (projIci Y r)‖ ≤
        (∫ t : ℝ in Ici T, |K a (projIci Y r) (projIci 0 t)|) * ‖F‖ := hbound
    _ ≤ (∫ t : ℝ in Ici T, |K a (projIci Y r) (projIci 0 t)|) * (‖F‖ + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hmass
    _ < ε / (‖F‖ + 1) * (‖F‖ + 1) :=
      mul_lt_mul_of_pos_right (htail a (projIci Y r)) hn
    _ = ε := div_mul_cancel₀ ε hn.ne'

theorem affine_fixedPoint_tendsto_one
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)), |K a y t| ≤ w t)
    (hCausal : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)),
      (t : ℝ) ≤ (y : ℝ) - Y → K a y t = 0)
    (a : A) (v : Ici Y →ᵇ ℝ)
    (hv : v = 1 + causalOperator K hK w hw hBound a v) :
    Tendsto (fun r : ℝ => v (projIci Y r)) atTop (𝓝 (1 : ℝ)) := by
  have hlim : Tendsto (fun r : ℝ =>
      1 + causalOperator K hK w hw hBound a v (projIci Y r)) atTop (𝓝 (1 + 0 : ℝ)) :=
    tendsto_const_nhds.add (causalOperator_tendsto_zero K hK w hw hBound hCausal a v)
  have heq (r : ℝ) : v (projIci Y r) =
      1 + causalOperator K hK w hw hBound a v (projIci Y r) := by
    have h := congrArg (fun F : Ici Y →ᵇ ℝ => F (projIci Y r)) hv
    exact h
  simpa only [heq, add_zero] using hlim

end GiantVortex.CausalOperatorDecay

end
