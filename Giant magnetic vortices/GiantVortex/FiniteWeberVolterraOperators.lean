module

public import GiantVortex.FiniteWeberVolterraBounds
public import GiantVortex.FiniteWeberVolterraLinearity
public import GiantVortex.FiniteWeberVolterraExtension
public import Mathlib.Analysis.Normed.Operator.Basic

public section

open Set MeasureTheory

namespace GiantVortex.FiniteWeberVolterra

@[expose] noncomputable def terminalOutput {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (f : C(Icc a b, ℝ)) : C(Icc a b, ℝ) := by
  exact ⟨fun x => terminalValue p E (intervalExtend hab f) a b x,
    (continuousOn_terminalValue hp hE (continuous_intervalExtend hab f).continuousOn hp0).domRestrict⟩

@[expose] noncomputable def initialOutput {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (f : C(Icc a b, ℝ)) : C(Icc a b, ℝ) := by
  exact ⟨fun x => initialValue p E (intervalExtend hab f) a x,
    (continuousOn_initialValue hp hE (continuous_intervalExtend hab f).continuousOn hp0).domRestrict⟩

theorem terminalOutput_add {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (f g : C(Icc a b, ℝ)) :
    terminalOutput hab hp hE hp0 (f + g) =
      terminalOutput hab hp hE hp0 f + terminalOutput hab hp hE hp0 g := by
  apply ContinuousMap.ext
  intro x
  change terminalValue p E (intervalExtend hab (f + g)) a b x = _
  rw [intervalExtend_add]
  exact terminalValue_add hp hE (continuous_intervalExtend hab f).continuousOn
    (continuous_intervalExtend hab g).continuousOn hp0 x.property

theorem initialOutput_add {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (f g : C(Icc a b, ℝ)) :
    initialOutput hab hp hE hp0 (f + g) =
      initialOutput hab hp hE hp0 f + initialOutput hab hp hE hp0 g := by
  exact ContinuousMap.ext fun x =>
    (congrArg (fun v => initialValue p E v a x) (intervalExtend_add hab f g)).trans
      (initialValue_add hp hE (continuous_intervalExtend hab f).continuousOn
        (continuous_intervalExtend hab g).continuousOn hp0 x.property)

theorem terminalOutput_smul {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (c : ℝ) (f : C(Icc a b, ℝ)) :
    terminalOutput hab hp hE hp0 (c • f) = c • terminalOutput hab hp hE hp0 f := by
  exact ContinuousMap.ext fun x =>
    (congrArg (fun v => terminalValue p E v a b x) (intervalExtend_smul hab c f)).trans
      (terminalValue_const_mul hp hE (continuous_intervalExtend hab f).continuousOn hp0 x.property c)

theorem initialOutput_smul {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (c : ℝ) (f : C(Icc a b, ℝ)) :
    initialOutput hab hp hE hp0 (c • f) = c • initialOutput hab hp hE hp0 f := by
  exact ContinuousMap.ext fun x =>
    (congrArg (fun v => initialValue p E v a x) (intervalExtend_smul hab c f)).trans
      (initialValue_const_mul hp hE (continuous_intervalExtend hab f).continuousOn hp0 x.property c)

theorem norm_terminalOutput_le {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (f : C(Icc a b, ℝ)) :
    ‖terminalOutput hab hp hE hp0 f‖ ≤ (∫ s in a..b, |E s| / p s) / 2 * ‖f‖ := by
  exact (ContinuousMap.norm_le _ (mul_nonneg
    (div_nonneg (weighted_mass_nonneg hab hp0) zero_le_two) (norm_nonneg f))).2
      (fun x => abs_terminalValue_le hp hE (continuous_intervalExtend hab f).continuousOn hp0
        (norm_nonneg f) (fun s _ => abs_intervalExtend_le hab f s) le_rfl x.property)

theorem norm_initialOutput_le {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (f : C(Icc a b, ℝ)) :
    ‖initialOutput hab hp hE hp0 f‖ ≤ (∫ s in a..b, |E s| / p s) / 2 * ‖f‖ := by
  exact (ContinuousMap.norm_le _ (mul_nonneg
    (div_nonneg (weighted_mass_nonneg hab hp0) zero_le_two) (norm_nonneg f))).2
      (fun x => abs_initialValue_le hp hE (continuous_intervalExtend hab f).continuousOn hp0
        (norm_nonneg f) (fun s _ => abs_intervalExtend_le hab f s) le_rfl x.property)

@[expose] noncomputable def terminalLinear {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) : C(Icc a b, ℝ) →ₗ[ℝ] C(Icc a b, ℝ) := by
  exact {
    toFun := terminalOutput hab hp hE hp0
    map_add' := terminalOutput_add hab hp hE hp0
    map_smul' := terminalOutput_smul hab hp hE hp0 }

@[expose] noncomputable def initialLinear {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) : C(Icc a b, ℝ) →ₗ[ℝ] C(Icc a b, ℝ) := by
  exact {
    toFun := initialOutput hab hp hE hp0
    map_add' := initialOutput_add hab hp hE hp0
    map_smul' := initialOutput_smul hab hp hE hp0 }

@[expose] noncomputable def terminalOperator {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) : C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) := by
  exact (terminalLinear hab hp hE hp0).mkContinuous
    ((∫ s in a..b, |E s| / p s) / 2) (norm_terminalOutput_le hab hp hE hp0)

@[expose] noncomputable def initialOperator {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) : C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) := by
  exact (initialLinear hab hp hE hp0).mkContinuous
    ((∫ s in a..b, |E s| / p s) / 2) (norm_initialOutput_le hab hp hE hp0)

theorem norm_terminalOperator_le {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) :
    ‖terminalOperator hab hp hE hp0‖ ≤ (∫ s in a..b, |E s| / p s) / 2 := by
  exact (terminalLinear hab hp hE hp0).mkContinuous_norm_le
    (div_nonneg (weighted_mass_nonneg hab hp0) zero_le_two) (norm_terminalOutput_le hab hp hE hp0)

theorem norm_initialOperator_le {a b : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) :
    ‖initialOperator hab hp hE hp0‖ ≤ (∫ s in a..b, |E s| / p s) / 2 := by
  exact (initialLinear hab hp hE hp0).mkContinuous_norm_le
    (div_nonneg (weighted_mass_nonneg hab hp0) zero_le_two) (norm_initialOutput_le hab hp hE hp0)

end GiantVortex.FiniteWeberVolterra

end
