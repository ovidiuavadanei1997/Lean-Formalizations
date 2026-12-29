module

public import GiantVortex.IntervalSquareRootJet

/-! Both directions of the second-order equation for intrinsic Langer jets. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

theorem conjugated_equation_iff {K T R : ℝ} (hKT : K ≤ T) (hTR : T < R)
    (V F : Icc K T → ℝ) (z y : Jet K T)
    (hy : ∀ x : Icc K T,
      value y x = Real.sqrt (R-x)*value z x ∧
      velocity y x = Real.sqrt (R-x)*velocity z x-value z x/(2*Real.sqrt (R-x))) :
    (∃ v : ℝ → ℝ, (∀ x : Icc K T, v x = velocity z x) ∧
      ∀ x : Icc K T, HasDerivWithinAt v
        (velocity z x/(R-x)+V x*value z x+F x) (Icc K T) (x:ℝ)) ↔
    (∃ q : ℝ → ℝ, (∀ x : Icc K T, q x = velocity y x) ∧
      ∀ x : Icc K T, HasDerivWithinAt q
        ((V x-1/(4*(R-x)^2))*value y x+Real.sqrt (R-x)*F x) (Icc K T) (x:ℝ)) := by
  constructor
  · rintro ⟨v, hv, hdv⟩
    let f := IccExtend hKT (value z)
    let q := fun t => Real.sqrt (R-t)*v t-f t/(2*Real.sqrt (R-t))
    have hf : ∀ x : Icc K T, f x = value z x := fun x => IccExtend_of_mem hKT _ x.property
    refine ⟨q, fun x => ?_, fun x => ?_⟩
    · dsimp only [q]
      rw [hv x, hf x]
      exact (hy x).2.symm
    · have hd := ScalarSquareRootConjugation.hasDerivWithinAt_conjugate_velocity
        (V := V x) (F := F x) (f := f) (x.property.2.trans_lt hTR)
        ((hasDerivWithinAt_IccExtend_value hKT z x).congr_deriv (hv x).symm)
        ((hdv x).congr_deriv (by rw [hv x, hf x]))
      exact hd.congr_deriv (by rw [hf x, ← (hy x).1])
  · rintro ⟨q, hq, hdq⟩
    let f := IccExtend hKT (value y)
    let v := fun t => q t/Real.sqrt (R-t)+f t/(2*(R-t)*Real.sqrt (R-t))
    have hf : ∀ x : Icc K T, f x = value y x := fun x => IccExtend_of_mem hKT _ x.property
    have hfinv : ∀ x : Icc K T, f x/Real.sqrt (R-x) = value z x := fun x => by
      rw [hf x, (hy x).1]
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (sub_pos.mpr (x.property.2.trans_lt hTR))).ne'
    have hv : ∀ x : Icc K T, v x = velocity z x := by
      intro x
      dsimp only [v]
      rw [hq x, hf x, (hy x).1, (hy x).2]
      have hs := (Real.sqrt_pos.mpr (sub_pos.mpr (x.property.2.trans_lt hTR))).ne'
      have hsq := Real.sq_sqrt (sub_nonneg.mpr (x.property.2.trans hTR.le))
      generalize he : Real.sqrt (R-x) = a at hs hsq ⊢
      rw [← hsq]
      field_simp [hs]
      ring
    refine ⟨v, hv, fun x => ?_⟩
    have hd := ScalarSquareRootConjugation.hasDerivWithinAt_inverse_conjugate_velocity
      (V := V x) (F := F x) (y := f) (x.property.2.trans_lt hTR)
      ((hasDerivWithinAt_IccExtend_value hKT y x).congr_deriv (hq x).symm)
      ((hdq x).congr_deriv (by rw [hf x]))
    exact hd.congr_deriv (by rw [hfinv x]; change v x/(R-x)+V x*value z x+F x = _; rw [hv x])

end GiantVortex.IntervalC1
end
