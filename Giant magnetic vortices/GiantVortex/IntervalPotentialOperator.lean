module

public import GiantVortex.IntervalContinuousLp

/-! Continuous matrix potentials on the full interval Sobolev space. -/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace GiantVortex.IntervalH2Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- Pointwise application of a continuous operator coefficient is bounded bilinear on L². -/
def potentialMultiply (hab : a < b) :
    C(Icc a b, F →L[ℝ] F) →L[ℝ]
      Lp F 2 (volume.restrict (Icc a b)) →L[ℝ] Lp F 2 (volume.restrict (Icc a b)) :=
  ((ContinuousLinearMap.id ℝ (F →L[ℝ] F)).holderL (volume.restrict (Icc a b)) ∞ 2 2).comp
    (continuousToLp hab ∞)

omit [CompleteSpace F] in
/-- The multiplication map acts by the literal pointwise coefficient. -/
theorem coeFn_potentialMultiply (hab : a < b) (Q : C(Icc a b, F →L[ℝ] F))
    (f : Lp F 2 (volume.restrict (Icc a b))) :
    potentialMultiply hab Q f =ᵐ[volume.restrict (Icc a b)] fun x => extend hab Q x (f x) := by
  have h := ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.id ℝ (F →L[ℝ] F))
    (continuousToLp hab ∞ Q) f
  exact h.trans ((coeFn_continuousToLp hab ∞ Q).mono fun x hx => congrArg (fun A => A (f x)) hx)

omit [CompleteSpace F] in
/-- A bounded coefficient multiplies L² with its usual supremum bound. -/
theorem norm_potentialMultiply_le (hab : a < b) (Q : C(Icc a b, F →L[ℝ] F))
    (f : Lp F 2 (volume.restrict (Icc a b))) : ‖potentialMultiply hab Q f‖ ≤ ‖Q‖ * ‖f‖ := by
  exact Lp.norm_le_mul_norm_of_ae_le_mul ((coeFn_potentialMultiply hab Q f).mono fun x hx =>
    hx ▸ ((Q (projIcc a b hab.le x)).le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm Q _) (norm_nonneg _)))

omit [CompleteSpace F] in
/-- Multiplication is continuous jointly in the uniform coefficient and the L² input. -/
theorem tendsto_potentialMultiply (hab : a < b)
    {Q : ℕ → C(Icc a b, F →L[ℝ] F)} {Q₀ : C(Icc a b, F →L[ℝ] F)}
    {f : ℕ → Lp F 2 (volume.restrict (Icc a b))}
    {f₀ : Lp F 2 (volume.restrict (Icc a b))}
    (hQ : Tendsto Q atTop (𝓝 Q₀)) (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun n => potentialMultiply hab (Q n) (f n)) atTop
      (𝓝 (potentialMultiply hab Q₀ f₀)) := by
  have hc : Continuous (fun p : C(Icc a b, F →L[ℝ] F) × Lp F 2 (volume.restrict (Icc a b)) =>
      potentialMultiply hab p.1 p.2) :=
    ((potentialMultiply hab).continuous.comp continuous_fst).clm_apply continuous_snd
  have h := hc.tendsto (Q₀, f₀)
  have hh := h.comp (hQ.prodMk_nhds hf)
  exact hh

/-- The differential expression D²-Q on the full H² domain, without trace constraints. -/
def secondOrderOperator (hab : a < b) (Q : C(Icc a b, F →L[ℝ] F)) :
    IntervalH2 F a b →L[ℝ] Lp F 2 (volume.restrict (Icc a b)) :=
  component 2 - (potentialMultiply hab Q).comp (component 0)

@[simp] theorem secondOrderOperator_apply (hab : a < b) (Q : C(Icc a b, F →L[ℝ] F))
    (u : IntervalH2 F a b) :
    secondOrderOperator hab Q u = component 2 u - potentialMultiply hab Q (component 0 u) := rfl

/-- Recovering the highest weak derivative is the elementary ODE estimate. -/
theorem norm_second_derivative_le (hab : a < b) (Q : C(Icc a b, F →L[ℝ] F))
    (u : IntervalH2 F a b) :
    ‖component 2 u‖ ≤ ‖secondOrderOperator hab Q u‖ + ‖Q‖ * ‖component 0 u‖ := by
  exact (norm_le_norm_sub_add (component 2 u) (potentialMultiply hab Q (component 0 u))).trans
    (add_le_add le_rfl (norm_potentialMultiply_le hab Q (component 0 u)))

/-- The full H² norm is bounded by the sum of the three L² component norms. -/
theorem norm_le_component_sum (u : IntervalH2 F a b) :
    ‖u‖ ≤ ‖component 0 u‖ + ‖component 1 u‖ + ‖component 2 u‖ := by
  have h := norm_sq u
  simp only [Fin.sum_univ_three] at h
  apply (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp
  nlinarith only [h, mul_nonneg (norm_nonneg (component 0 u)) (norm_nonneg (component 1 u)),
    mul_nonneg (norm_nonneg (component 0 u)) (norm_nonneg (component 2 u)),
    mul_nonneg (norm_nonneg (component 1 u)) (norm_nonneg (component 2 u))]

/-- The manuscript's elementary estimate, written in the two first-order component norms. -/
theorem norm_le_operator_add_first_order (hab : a < b) (Q : C(Icc a b, F →L[ℝ] F))
    (u : IntervalH2 F a b) :
    ‖u‖ ≤ ‖secondOrderOperator hab Q u‖ + (‖Q‖ + 1) * ‖component 0 u‖ + ‖component 1 u‖ := by
  calc
    ‖u‖ ≤ ‖component 0 u‖ + ‖component 1 u‖ + ‖component 2 u‖ := norm_le_component_sum u
    _ ≤ ‖component 0 u‖ + ‖component 1 u‖ +
        (‖secondOrderOperator hab Q u‖ + ‖Q‖ * ‖component 0 u‖) :=
      add_le_add le_rfl (norm_second_derivative_le hab Q u)
    _ = _ := by ring

end GiantVortex.IntervalH2Analysis
end
