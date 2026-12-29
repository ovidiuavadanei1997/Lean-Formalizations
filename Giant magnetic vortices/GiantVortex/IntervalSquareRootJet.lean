module

public import GiantVortex.ScalarSquareRootConjugation
public import GiantVortex.IntervalJetCalculus

/-! Intrinsic first jets for the exact square-root Langer conjugation. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

theorem exists_sqrt_times_jet {K T R : ℝ} (hKT : K ≤ T) (hTR : T < R) (z : Jet K T) :
    ∃ y : Jet K T, ∀ x : Icc K T,
      value y x = Real.sqrt (R-x)*value z x ∧
      velocity y x = Real.sqrt (R-x)*velocity z x-value z x/(2*Real.sqrt (R-x)) := by
  let f := IccExtend hKT (value z)
  let fp := IccExtend hKT (velocity z)
  let y := fun t => Real.sqrt (R-t)*f t
  let yp := fun t => Real.sqrt (R-t)*fp t-f t/(2*Real.sqrt (R-t))
  have hs : Continuous (fun t:ℝ => Real.sqrt (R-t)) :=
    Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  have hy : ContinuousOn y (Icc K T) := (hs.mul (value z).continuous.Icc_extend').continuousOn
  have hyp : ContinuousOn yp (Icc K T) :=
    (hs.mul (velocity z).continuous.Icc_extend').continuousOn.sub
      ((value z).continuous.Icc_extend'.continuousOn.div (continuousOn_const.mul hs.continuousOn)
        (fun x hx => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr (hx.2.trans_lt hTR))).ne'))
  have hd : ∀ x ∈ Icc K T, HasDerivWithinAt y (yp x) (Icc K T) x := fun x hx =>
    ScalarSquareRootConjugation.hasDerivWithinAt_sqrt_mul (hx.2.trans_lt hTR)
      ((hasDerivWithinAt_IccExtend_value hKT z ⟨x,hx⟩).congr_deriv
        (IccExtend_of_mem hKT (velocity z) hx).symm)
  refine ⟨ofFunctions y yp hy hyp hd, fun x => ?_⟩
  change y x = _ ∧ yp x = _
  simp only [y, yp, f, fp, IccExtend_of_mem hKT _ x.property, and_self]

end GiantVortex.IntervalC1
end
