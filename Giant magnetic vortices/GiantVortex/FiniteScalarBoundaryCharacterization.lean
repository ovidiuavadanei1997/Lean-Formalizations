module

public import GiantVortex.IntervalMixedBoundaryCharacterization
public import GiantVortex.IntervalConjugatedEquation

/-! The conjugated scalar response has exactly the manuscript's mixed boundary class. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.IntervalC1
open ScalarReductionOfOrder ScalarMixedGreenCalculus

theorem conjugated_response_iff_boundary {K T R C : ℝ} (hKT : K < T) (hTR : T < R)
    {V d dp : ℝ → ℝ}
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp ((V x-1/(4*(R-x)^2))*d x) (Icc K T) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (v : Jet K T) (hv : ∀ x : Icc K T, value v x = Real.sqrt (R-K)/Real.sqrt (R-x)*d x)
    (S Shat : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x)
    (F Fhalf : C(Icc K T, ℝ)) (hhalf : ∀ x, Fhalf x = Real.sqrt (R-x)*F x)
    (hShat : ∀ x, value (Shat F) x = value (S Fhalf) x/Real.sqrt (R-x))
    (z : Jet K T) :
    z = C • v+Shat F ↔
    (value z ⟨K,le_rfl,hKT.le⟩ = C ∧
      (∃ q : ℝ → ℝ, (∀ x : Icc K T, q x = velocity z x) ∧
        ∀ x : Icc K T, HasDerivWithinAt q
          (velocity z x/(R-x)+V x*value z x+F x) (Icc K T) (x:ℝ)) ∧
      (Real.sqrt (R-T)*value z ⟨T,hKT.le,le_rfl⟩)*dp T-
        (Real.sqrt (R-T)*velocity z ⟨T,hKT.le,le_rfl⟩-
          value z ⟨T,hKT.le,le_rfl⟩/(2*Real.sqrt (R-T)))*d T = 0) := by
  let h : Jet K T := ofFunctions d dp
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hdp x hx).continuousWithinAt) hd
  obtain ⟨y, hy⟩ := exists_sqrt_times_jet hKT.le hTR z
  have hscale : ∀ x : Icc K T,
      Real.sqrt (R-x)*value (C • v+Shat F) x = value ((C*Real.sqrt (R-K)) • h+S Fhalf) x := by
    intro x
    change Real.sqrt (R-x)*(C*value v x+value (Shat F) x) =
      (C*Real.sqrt (R-K))*d x+value (S Fhalf) x
    rw [hv, hShat]
    field_simp [(Real.sqrt_pos.mpr (sub_pos.mpr (x.property.2.trans_lt hTR))).ne']
  have hmap : z = C • v+Shat F ↔ y = (C*Real.sqrt (R-K)) • h+S Fhalf := by
    constructor
    · intro hz
      exact ext_value hKT (fun x => (hy x).1.trans
        ((congrArg (fun u => Real.sqrt (R-x)*value u x) hz).trans (hscale x)))
    · intro hyEq
      apply ext_value hKT
      intro x
      apply mul_left_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr (x.property.2.trans_lt hTR))).ne'
      exact (hy x).1.symm.trans ((congrArg (fun u => value u x) hyEq).trans (hscale x).symm)
  have hboundary := mixed_response_iff_boundary (C := C*Real.sqrt (R-K)) hKT hd hdp hdK hpos
    h (fun _ => rfl) S hS Fhalf y
  have hode := conjugated_equation_iff hKT.le hTR (fun x => V x) F z y hy
  have hleft : value y ⟨K,le_rfl,hKT.le⟩ = C*Real.sqrt (R-K) ↔
      value z ⟨K,le_rfl,hKT.le⟩ = C := by
    rw [(hy ⟨K,le_rfl,hKT.le⟩).1, mul_comm C]
    exact mul_right_inj' (Real.sqrt_pos.mpr (sub_pos.mpr (hKT.trans hTR))).ne'
  rw [hmap, hboundary]
  constructor
  · rintro ⟨hk, hq, hW⟩
    refine ⟨hleft.mp hk, hode.mpr ?_, ?_⟩
    · simpa only [hhalf] using hq
    · simpa only [(hy ⟨T,hKT.le,le_rfl⟩).1, (hy ⟨T,hKT.le,le_rfl⟩).2] using hW
  · rintro ⟨hk, hq, hW⟩
    refine ⟨hleft.mpr hk, ?_, ?_⟩
    · simpa only [hhalf] using hode.mp hq
    · simpa only [(hy ⟨T,hKT.le,le_rfl⟩).1, (hy ⟨T,hKT.le,le_rfl⟩).2] using hW

end GiantVortex.IntervalC1
end
