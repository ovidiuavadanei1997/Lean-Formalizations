module

public import GiantVortex.IntervalH2WeakCompactness
public import GiantVortex.IntervalPotentialOperator

/-! Passing the differential expression to a common weak-H² / strong-C¹ limit. -/

noncomputable section
public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace GiantVortex.IntervalH2Analysis
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- Strong convergence of a continuous representative implies strong convergence of its L² class. -/
theorem tendsto_component_of_representative (hab : a < b) (i : Fin 2)
    {u : ℕ → IntervalH2 F a b} {v : IntervalH2 F a b}
    (h : Tendsto (fun n => representative hab i (u n)) atTop (𝓝 (representative hab i v))) :
    Tendsto (fun n => component i.castSucc (u n)) atTop (𝓝 (component i.castSucc v)) := by
  simpa only [Function.comp_def, continuousToLp_representative] using ((continuousToLp hab 2).continuous.tendsto
    (representative hab i v)).comp h

/-- A vanishing residual and uniform coefficient convergence identify the limit equation. -/
theorem secondOrderOperator_eq_zero_of_limits (hab : a < b)
    {Q : ℕ → C(Icc a b, F →L[ℝ] F)} {Q₀ : C(Icc a b, F →L[ℝ] F)}
    {u : ℕ → IntervalH2 F a b} {v : IntervalH2 F a b}
    (hQ : Tendsto Q atTop (𝓝 Q₀))
    (hw : ∀ L : IntervalH2 F a b →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L v)))
    (h0 : Tendsto (fun n => representative hab 0 (u n)) atTop (𝓝 (representative hab 0 v)))
    (hA : Tendsto (fun n => secondOrderOperator hab (Q n) (u n)) atTop (𝓝 0)) :
    secondOrderOperator hab Q₀ v = 0 := by
  have hpot := tendsto_potentialMultiply hab hQ
    (tendsto_component_of_representative hab 0 h0)
  have h2 : Tendsto (fun n => component 2 (u n)) atTop
      (𝓝 (potentialMultiply hab Q₀ (component 0 v))) := by
    simpa only [Fin.castSucc_zero, secondOrderOperator_apply, sub_add_cancel, zero_add] using hA.add hpot
  rw [secondOrderOperator_apply, sub_eq_zero]
  exact ext_inner_left ℝ fun z => tendsto_nhds_unique
    (hw ((innerSL ℝ z).comp (component 2)))
    (((innerSL ℝ z).continuous.tendsto _).comp h2)

/-- The final contradiction step: zero first-order limit and residual force strong H² convergence. -/
theorem tendsto_zero_of_residual_and_first_order (hab : a < b)
    {Q : ℕ → C(Icc a b, F →L[ℝ] F)} {Q₀ : C(Icc a b, F →L[ℝ] F)}
    {u : ℕ → IntervalH2 F a b} (hQ : Tendsto Q atTop (𝓝 Q₀))
    (h0 : Tendsto (fun n => representative hab 0 (u n)) atTop (𝓝 (representative hab 0 0)))
    (h1 : Tendsto (fun n => representative hab 1 (u n)) atTop (𝓝 (representative hab 1 0)))
    (hA : Tendsto (fun n => secondOrderOperator hab (Q n) (u n)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have h00 : Tendsto (fun n => component 0 (u n)) atTop (𝓝 0) := by
    simpa only [Fin.castSucc_zero, map_zero] using tendsto_component_of_representative hab 0 h0
  have h01 : Tendsto (fun n => component 1 (u n)) atTop (𝓝 0) := by
    simpa only [Fin.castSucc_one, map_zero] using tendsto_component_of_representative hab 1 h1
  have hqn := hQ.norm (E := C(Icc a b, F →L[ℝ] F))
  have hb := (hA.norm.add ((hqn.add_const 1).mul h00.norm)).add h01.norm
  simp only [norm_zero, mul_zero, add_zero] at hb
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg (u n))
      (fun n => norm_le_operator_add_first_order hab (Q n) (u n)) hb)

end GiantVortex.IntervalH2Analysis
end
