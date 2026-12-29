module

public import GiantVortex.LeftlineKernelBCFContinuityV1
public import GiantVortex.LeftlineCausalKernelContinuityV1
import Mathlib.Tactic.Linarith

/-! Causal integral operators on one common bounded-continuous carrier.
One actual integrable majorant produces row integrability, row mass and
uniform input tails before either operator construction or parameter
continuity is asserted. No physical solution is selected. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CausalOperatorContinuity

variable {A : Type*} [MetricSpace A] {Y : ℝ}

private theorem kernel_joint_continuous
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (a : A) : Continuous (fun z : Ici Y × Ici (0 : ℝ) => K a z.1 z.2) :=
  hK.comp (continuous_const.prodMk continuous_id)

/-- Actual row integrability and mass are produced from the one majorant. -/
theorem row_integrable_and_mass_le
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)), |K a y t| ≤ w t)
    (a : A) (y : Ici Y) :
    IntegrableOn (fun t : ℝ => K a y (projIci 0 t)) (Ici 0) ∧
      (∫ t : ℝ in Ici 0, |K a y (projIci 0 t)|) ≤
        ∫ t : ℝ in Ici 0, |w t| := by
  have hi := KernelBCFOperator.kernel_integrableOn (K a)
    (kernel_joint_continuous K hK a) w hw (hBound a) y
  refine ⟨hi, ?_⟩
  apply setIntegral_mono_on hi.abs hw.abs measurableSet_Ici
  intro t ht
  have hp : projIci (0 : ℝ) t = (⟨t, ht⟩ : Ici (0 : ℝ)) := projIci_of_mem ht
  rw [hp]
  exact (hBound a y ⟨t, ht⟩).trans (le_abs_self _)

/-- The actual integrable absolute majorant supplies one small input tail
before every parameter and output point. -/
theorem exists_uniform_input_tail
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)), |K a y t| ≤ w t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (a : A) (y : Ici Y),
      (∫ t : ℝ in Ici T, |K a y (projIci 0 t)|) < ε := by
  have hwabs : IntegrableOn (fun t : ℝ => |w t|) (Ici 0) := hw.abs
  have hlim := (tendsto_integral_Ico_integral_Ici (0 : ℝ) hwabs tendsto_id).const_sub
    (∫ t : ℝ in Ici 0, |w t|)
  have hlim' : Tendsto
      (fun T : ℝ => (∫ t : ℝ in Ici 0, |w t|) - ∫ t : ℝ in Ico 0 T, |w t|)
      atTop (𝓝 0) := by
    simpa only [sub_self, id_eq] using hlim
  have htail : Tendsto (fun T : ℝ => ∫ t : ℝ in Ici T, |w t|) atTop (𝓝 0) := by
    apply hlim'.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have heq := intervalIntegral.integral_Ici_sub_Ici hwabs hT
    linarith only [heq]
  have hsmall : ∀ᶠ T : ℝ in atTop, (∫ t : ℝ in Ici T, |w t|) < ε :=
    htail.eventually (gt_mem_nhds hε)
  obtain ⟨T, hT, hTsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and hsmall).exists
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  refine ⟨T, hT, ?_⟩
  intro a y
  have hi := (row_integrable_and_mass_le K hK w hw hBound a y).1
  apply (setIntegral_mono_on
    (hi.mono_set (Ici_subset_Ici.mpr hT0)).abs
    (hwabs.mono_set (Ici_subset_Ici.mpr hT0)) measurableSet_Ici ?_).trans_lt hTsmall
  intro t ht
  have ht0 : 0 ≤ t := hT0.trans ht
  have hp : projIci (0 : ℝ) t = (⟨t, ht0⟩ : Ici (0 : ℝ)) := projIci_of_mem ht0
  rw [hp]
  exact (hBound a y ⟨t, ht0⟩).trans (le_abs_self _)

/-- The literal integral operator, with all mass and analytic structure
produced on the entire common carrier before it is bundled. -/
@[expose] noncomputable def causalOperator
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)), |K a y t| ≤ w t)
    (a : A) : (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ) :=
  KernelBCFOperator.kernelOperator (K a) (hK.comp (continuous_const.prodMk continuous_id))
    w hw (hBound a) (∫ t : ℝ in Ici 0, |w t|)
    (fun y => (row_integrable_and_mass_le K hK w hw hBound a y).2)
    (integral_nonneg (fun t => abs_nonneg (w t)))

theorem causalOperator_apply
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)), |K a y t| ≤ w t)
    (a : A) (F : Ici Y →ᵇ ℝ) (y : Ici Y) :
    causalOperator K hK w hw hBound a F y =
      ∫ t : ℝ in Ici 0, K a y (projIci 0 t) * F (projIci Y (Y + t)) := rfl

theorem norm_causalOperator_le
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)), |K a y t| ≤ w t)
    (a : A) :
    ‖causalOperator K hK w hw hBound a‖ ≤ ∫ t : ℝ in Ici 0, |w t| := by
  unfold causalOperator
  apply KernelBCFOperator.norm_kernelOperator_le

theorem continuous_causalOperator
    (K : A → Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : A × (Ici Y × Ici (0 : ℝ)) => K z.1 z.2.1 z.2.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)), |K a y t| ≤ w t)
    (hCausal : ∀ (a : A) (y : Ici Y) (t : Ici (0 : ℝ)),
      (t : ℝ) ≤ (y : ℝ) - Y → K a y t = 0) :
    Continuous (fun a : A => causalOperator K hK w hw hBound a) := by
  unfold causalOperator
  apply KernelBCFOperator.continuous_kernelOperator_of_l1_rows
  intro b ε hε
  exact CausalKernelContinuity.eventually_integral_norm_sub_lt_of_causal
    K hK (fun a y => (row_integrable_and_mass_le K hK w hw hBound a y).1)
    hCausal (fun ε hε => exists_uniform_input_tail K hK w hw hBound ε hε) b ε hε

end GiantVortex.CausalOperatorContinuity

end
