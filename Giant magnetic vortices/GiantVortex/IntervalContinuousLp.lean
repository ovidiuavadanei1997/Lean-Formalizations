module

public import GiantVortex.IntervalH2Traces
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.Holder

/-! Continuous interval functions as Lp classes for the same restricted measure. -/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace GiantVortex.IntervalH2Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- Restricting a continuous interval function to its Lp class is bounded and linear. -/
def continuousToLp (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(Icc a b, F) →L[ℝ] Lp F p (volume.restrict (Icc a b)) :=
  (BoundedContinuousFunction.toLp p (volume.restrict (Icc a b)) ℝ).comp
    ((BoundedContinuousFunction.compContinuousCLM F ℝ
      ⟨projIcc a b hab.le, continuous_projIcc⟩).comp
      (ContinuousMap.linearIsometryBoundedOfCompact (Icc a b) F ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace F] in
/-- Its function class is exactly the continuous representative on the interval. -/
theorem coeFn_continuousToLp (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : C(Icc a b, F)) :
    continuousToLp hab p f =ᵐ[volume.restrict (Icc a b)] extend hab f :=
  BoundedContinuousFunction.coeFn_toLp p (volume.restrict (Icc a b)) ℝ _

omit [CompleteSpace F] in
/-- Passing to L∞ does not increase the sup norm. -/
theorem norm_continuousToLp_top_le (hab : a < b) (f : C(Icc a b, F)) :
    ‖continuousToLp hab ∞ f‖ ≤ ‖f‖ := by
  have h : ∀ᵐ x ∂volume.restrict (Icc a b), ‖continuousToLp hab ∞ f x‖ ≤ ‖f‖ :=
    (coeFn_continuousToLp hab ∞ f).mono fun x hx =>
      hx ▸ ContinuousMap.norm_coe_le_norm f (projIcc a b hab.le x)
  simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul] using
    Lp.norm_le_of_ae_bound (norm_nonneg f) h

/-- The canonical representative returns the original L² component. -/
theorem continuousToLp_representative (hab : a < b) (i : Fin 2) (u : IntervalH2 F a b) :
    continuousToLp hab 2 (representative hab i u) = component i.castSucc u := by
  apply Lp.ext
  filter_upwards [coeFn_continuousToLp hab 2 (representative hab i u),
    represents_representative hab i u, ae_restrict_mem measurableSet_Icc] with x hx hu hmem
  exact hx.trans ((extend_apply hab _ ⟨x, hmem⟩).trans (hu hmem).symm)

end GiantVortex.IntervalH2Analysis
end
