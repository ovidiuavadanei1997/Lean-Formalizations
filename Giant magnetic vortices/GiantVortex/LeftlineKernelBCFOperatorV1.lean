module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Ring

/-! Literal integral operators on one fixed bounded-continuous carrier.
Actual integrability is supplied by a common integrable majorant, and the
bounded-continuous output is constructed from the actual integral. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.KernelBCFOperator

variable {Y : ℝ}

private theorem continuous_retraction (c : ℝ) : Continuous (projIci c : ℝ → Ici c) :=
  (continuous_const.max continuous_id).subtype_mk (fun s => le_max_left c s)

theorem kernel_integrableOn
    (K : Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : Ici Y × Ici (0 : ℝ) => K z.1 z.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (y : Ici Y) (t : Ici (0 : ℝ)), |K y t| ≤ w t)
    (y : Ici Y) :
    IntegrableOn (fun t : ℝ => K y (projIci 0 t)) (Ici 0) := by
  have hc : Continuous (fun t : ℝ => K y (projIci 0 t)) :=
    hK.comp (continuous_const.prodMk (continuous_retraction 0))
  apply hw.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hp : projIci 0 t = (⟨t, ht⟩ : Ici (0 : ℝ)) := projIci_of_mem ht
  simpa only [Real.norm_eq_abs, hp] using hBound y ⟨t, ht⟩

theorem kernel_mul_integrableOn
    (K : Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : Ici Y × Ici (0 : ℝ) => K z.1 z.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (y : Ici Y) (t : Ici (0 : ℝ)), |K y t| ≤ w t)
    (F : Ici Y →ᵇ ℝ) (y : Ici Y) :
    IntegrableOn
      (fun t : ℝ => K y (projIci 0 t) * F (projIci Y (Y + t))) (Ici 0) := by
  have hKernel : Continuous (fun t : ℝ => K y (projIci 0 t)) :=
    hK.comp (continuous_const.prodMk (continuous_retraction 0))
  have hInput : Continuous (fun t : ℝ => F (projIci Y (Y + t))) :=
    F.continuous.comp ((continuous_retraction Y).comp (continuous_const.add continuous_id))
  have hProduct : Continuous (fun t : ℝ =>
      K y (projIci 0 t) * F (projIci Y (Y + t))) := hKernel.mul hInput
  apply (hw.mul_const ‖F‖).mono' hProduct.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  have hp : projIci 0 t = (⟨t, ht⟩ : Ici (0 : ℝ)) := projIci_of_mem ht
  have hk : |K y (projIci 0 t)| ≤ w t := by
    simpa only [hp] using hBound y ⟨t, ht⟩
  exact mul_le_mul hk (F.norm_coe_le_norm _) (abs_nonneg _) (le_trans (abs_nonneg _) hk)

theorem integral_kernel_mul_continuous
    (K : Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : Ici Y × Ici (0 : ℝ) => K z.1 z.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (y : Ici Y) (t : Ici (0 : ℝ)), |K y t| ≤ w t)
    (F : Ici Y →ᵇ ℝ) :
    Continuous (fun y : Ici Y => ∫ t : ℝ in Ici 0,
      K y (projIci 0 t) * F (projIci Y (Y + t))) := by
  refine continuous_of_dominated (μ := volume.restrict (Ici 0))
    (bound := fun t : ℝ => w t * ‖F‖) ?_ ?_ (hw.mul_const ‖F‖) ?_
  · intro y
    exact (kernel_mul_integrableOn K hK w hw hBound F y).aestronglyMeasurable
  · intro y
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have hp : projIci 0 t = (⟨t, ht⟩ : Ici (0 : ℝ)) := projIci_of_mem ht
    have hk : |K y (projIci 0 t)| ≤ w t := by
      simpa only [hp] using hBound y ⟨t, ht⟩
    exact mul_le_mul hk (F.norm_coe_le_norm _) (abs_nonneg _) (le_trans (abs_nonneg _) hk)
  · apply Eventually.of_forall
    intro t
    exact (hK.comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem norm_integral_kernel_mul_le
    (K : Ici Y → Ici (0 : ℝ) → ℝ)
    (hK : Continuous (fun z : Ici Y × Ici (0 : ℝ) => K z.1 z.2))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
    (hBound : ∀ (y : Ici Y) (t : Ici (0 : ℝ)), |K y t| ≤ w t)
    (C : ℝ)
    (hMass : ∀ y : Ici Y, (∫ t : ℝ in Ici 0, |K y (projIci 0 t)|) ≤ C)
    (F : Ici Y →ᵇ ℝ) (y : Ici Y) :
    ‖∫ t : ℝ in Ici 0, K y (projIci 0 t) * F (projIci Y (Y + t))‖ ≤ C * ‖F‖ := by
  have hi := ((kernel_integrableOn K hK w hw hBound y).abs).mul_const ‖F‖
  have hb : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ‖K y (projIci 0 t) * F (projIci Y (Y + t))‖ ≤ |K y (projIci 0 t)| * ‖F‖ := by
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (abs_nonneg _)
  have h := norm_integral_le_of_norm_le hi hb
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hMass y) (norm_nonneg F))

section Bundle

variable (K : Ici Y → Ici (0 : ℝ) → ℝ)
  (hK : Continuous (fun z : Ici Y × Ici (0 : ℝ) => K z.1 z.2))
  (w : ℝ → ℝ) (hw : IntegrableOn w (Ici 0))
  (hBound : ∀ (y : Ici Y) (t : Ici (0 : ℝ)), |K y t| ≤ w t)
  (C : ℝ)
  (hMass : ∀ y : Ici Y, (∫ t : ℝ in Ici 0, |K y (projIci 0 t)|) ≤ C)

/-- The actual integral, with its continuity and bound produced above. -/
@[expose] noncomputable def kernelBCF (F : Ici Y →ᵇ ℝ) : Ici Y →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y : Ici Y => ∫ t : ℝ in Ici 0,
      K y (projIci 0 t) * F (projIci Y (Y + t)))
    (integral_kernel_mul_continuous K hK w hw hBound F)
    (C * ‖F‖) (norm_integral_kernel_mul_le K hK w hw hBound C hMass F)

theorem kernelBCF_apply (F : Ici Y →ᵇ ℝ) (y : Ici Y) :
    kernelBCF K hK w hw hBound C hMass F y =
      ∫ t : ℝ in Ici 0, K y (projIci 0 t) * F (projIci Y (Y + t)) := rfl

theorem norm_kernelBCF_le (hC : 0 ≤ C) (F : Ici Y →ᵇ ℝ) :
    ‖kernelBCF K hK w hw hBound C hMass F‖ ≤ C * ‖F‖ := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg F))).2
  intro y
  exact norm_integral_kernel_mul_le K hK w hw hBound C hMass F y

theorem kernelBCF_add (F G : Ici Y →ᵇ ℝ) :
    kernelBCF K hK w hw hBound C hMass (F + G) =
      kernelBCF K hK w hw hBound C hMass F +
        kernelBCF K hK w hw hBound C hMass G := by
  apply BoundedContinuousFunction.ext
  intro y
  change (∫ t : ℝ in Ici 0, K y (projIci 0 t) * (F + G) (projIci Y (Y + t))) =
    (∫ t : ℝ in Ici 0, K y (projIci 0 t) * F (projIci Y (Y + t))) +
      ∫ t : ℝ in Ici 0, K y (projIci 0 t) * G (projIci Y (Y + t))
  have heq :
      (fun t : ℝ => K y (projIci 0 t) * (F + G) (projIci Y (Y + t))) =
      (fun t : ℝ => K y (projIci 0 t) * F (projIci Y (Y + t)) +
        K y (projIci 0 t) * G (projIci Y (Y + t))) := by
    funext t
    change K y (projIci 0 t) * (F (projIci Y (Y + t)) + G (projIci Y (Y + t))) = _
    ring
  rw [heq, integral_add (kernel_mul_integrableOn K hK w hw hBound F y)
    (kernel_mul_integrableOn K hK w hw hBound G y)]

theorem kernelBCF_smul (c : ℝ) (F : Ici Y →ᵇ ℝ) :
    kernelBCF K hK w hw hBound C hMass (c • F) =
      c • kernelBCF K hK w hw hBound C hMass F := by
  apply BoundedContinuousFunction.ext
  intro y
  change (∫ t : ℝ in Ici 0, K y (projIci 0 t) * (c • F) (projIci Y (Y + t))) =
    c * ∫ t : ℝ in Ici 0, K y (projIci 0 t) * F (projIci Y (Y + t))
  have heq :
      (fun t : ℝ => K y (projIci 0 t) * (c • F) (projIci Y (Y + t))) =
      (fun t : ℝ => c * (K y (projIci 0 t) * F (projIci Y (Y + t)))) := by
    funext t
    change K y (projIci 0 t) * (c * F (projIci Y (Y + t))) = _
    ring
  rw [heq, integral_const_mul]

@[expose] noncomputable def kernelLinearMap : (Ici Y →ᵇ ℝ) →ₗ[ℝ] (Ici Y →ᵇ ℝ) where
  toFun := kernelBCF K hK w hw hBound C hMass
  map_add' := kernelBCF_add K hK w hw hBound C hMass
  map_smul' := kernelBCF_smul K hK w hw hBound C hMass

@[expose] noncomputable def kernelOperator (hC : 0 ≤ C) :
    (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ) :=
  (kernelLinearMap K hK w hw hBound C hMass).mkContinuous C
    (norm_kernelBCF_le K hK w hw hBound C hMass hC)

theorem kernelOperator_apply (hC : 0 ≤ C) (F : Ici Y →ᵇ ℝ) (y : Ici Y) :
    kernelOperator K hK w hw hBound C hMass hC F y =
      ∫ t : ℝ in Ici 0, K y (projIci 0 t) * F (projIci Y (Y + t)) := rfl

theorem norm_kernelOperator_le (hC : 0 ≤ C) :
    ‖kernelOperator K hK w hw hBound C hMass hC‖ ≤ C :=
  (kernelLinearMap K hK w hw hBound C hMass).mkContinuous_norm_le hC
    (norm_kernelBCF_le K hK w hw hBound C hMass hC)

end Bundle

end GiantVortex.KernelBCFOperator

end
