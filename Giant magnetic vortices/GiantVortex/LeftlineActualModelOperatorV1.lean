module

public import GiantVortex.LeftlineKernelBCFContinuityV1
public import GiantVortex.LeftlineModelRowParameterContinuityV1

/-! The actual unweighted model operator on a single fixed ray. Every
integrability, mass and continuity input is produced from the literal row. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineActualModelOperatorV1

open LeftlineModelRowsV1

theorem model_row_joint_continuous {Y : ℝ} (hY : 0 < Y) (ν : ℝ) :
    Continuous (fun z : Ici Y × Ici (0 : ℝ) => shiftedModelRow ν Y z.1 (z.2 : ℝ)) :=
  (continuous_shiftedModelRow hY).comp (continuous_const.prodMk continuous_id)

theorem model_row_mass_le_common_cutoff {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (ν : Icc νlo νhi) (y : Ici Y) :
    (∫ t : ℝ in Ici 0, |shiftedModelRow ν Y y (projIci 0 t : ℝ)|) ≤ coefficientBound νhi / Y ^ 2 := by
  have hm := ((shiftedModelRow_integrable_and_tail hνlo hY hcut ν y).2 0 le_rfl).2
  calc
    (∫ t : ℝ in Ici 0, |shiftedModelRow ν Y y (projIci 0 t : ℝ)|) =
        ∫ t : ℝ in Ici 0, |shiftedModelRow ν Y y t| := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro t ht
      have hp := congrArg Subtype.val (projIci_of_mem (a := (0 : ℝ)) (x := t) ht)
      change |shiftedModelRow ν Y y (projIci 0 t : ℝ)| = _
      rw [hp]
    _ ≤ _ := by simpa only [add_zero] using hm

variable {νlo νhi Y : ℝ}

/-- The source's unweighted Volterra map, with all analytical structure
produced on the whole declared numerical parameter window. -/
@[expose] noncomputable def modelOperator
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2) (ν : Icc νlo νhi) :
    (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ) :=
  KernelBCFOperator.kernelOperator
    (fun (y : Ici Y) (t : Ici (0 : ℝ)) => shiftedModelRow ν Y y (t : ℝ)) (model_row_joint_continuous (zero_lt_one.trans_le hY) ν)
    (fun t : ℝ => 2 * coefficientBound νhi / (Y + t) ^ 3)
    (shifted_cubic_majorant (B := coefficientBound νhi)
      (zero_lt_one.trans_le hY) le_rfl).1
    (fun y t => abs_shiftedModelRow_le hνlo hY hcut ν y t.property)
    (coefficientBound νhi / Y ^ 2) (model_row_mass_le_common_cutoff hνlo hY hcut ν)
    (div_nonneg (coefficientBound_nonneg (hνlo.le.trans hwindow)) (sq_nonneg Y))

theorem modelOperator_apply_shifted
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (ν : Icc νlo νhi) (F : Ici Y →ᵇ ℝ) (y : Ici Y) :
    modelOperator hνlo hwindow hY hcut ν F y =
      ∫ t : ℝ in Ici 0, shiftedModelRow ν Y y t * F (projIci Y (Y + t)) := by
  change (∫ t : ℝ in Ici 0, shiftedModelRow ν Y y (projIci 0 t : ℝ) * F (projIci Y (Y + t))) = _
  apply setIntegral_congr_fun measurableSet_Ici
  intro t ht
  have hp := congrArg Subtype.val (projIci_of_mem (a := (0 : ℝ)) (x := t) ht)
  change shiftedModelRow ν Y y (projIci 0 t : ℝ) * F (projIci Y (Y + t)) = _
  rw [hp]

theorem norm_modelOperator_le
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2) (ν : Icc νlo νhi) :
    ‖modelOperator hνlo hwindow hY hcut ν‖ ≤ coefficientBound νhi / Y ^ 2 := by
  unfold modelOperator
  apply KernelBCFOperator.norm_kernelOperator_le

set_option backward.isDefEq.respectTransparency false in
theorem continuous_modelOperator
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2) :
    Continuous (fun ν : Icc νlo νhi => modelOperator hνlo hwindow hY hcut ν) := by
  unfold modelOperator
  apply KernelBCFOperator.continuous_kernelOperator_of_l1_rows
  intro ν₀ ε hε
  have h := LeftlineModelRowParameterContinuityV1.eventually_integral_model_row_difference_lt
    hνlo hwindow hY hcut ν₀ ε hε
  filter_upwards [h] with ν hν y
  calc
    (∫ t : ℝ in Ici 0, |shiftedModelRow ν Y y (projIci 0 t : ℝ) - shiftedModelRow ν₀ Y y (projIci 0 t : ℝ)|) =
        ∫ t : ℝ in Ici 0, |shiftedModelRow ν Y y t - shiftedModelRow ν₀ Y y t| := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro t ht
      have hp := congrArg Subtype.val (projIci_of_mem (a := (0 : ℝ)) (x := t) ht)
      change |shiftedModelRow ν Y y (projIci 0 t : ℝ) -
        shiftedModelRow ν₀ Y y (projIci 0 t : ℝ)| = _
      rw [hp]
    _ < ε := hν y

end GiantVortex.LeftlineActualModelOperatorV1

end
