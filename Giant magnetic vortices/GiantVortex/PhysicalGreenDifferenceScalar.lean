module

public import GiantVortex.PhysicalGreenDifferenceCalculus
public import GiantVortex.FiniteScalarBoundaryCharacterization

/-! Scalar Green uniqueness after subtracting the endpoint correction. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.IntervalC1
open ScalarReductionOfOrder ScalarMixedGreenCalculus

/-- The correction is in the physical scalar variable, hence its terminal trace
is the Wronskian of its square-root conjugate with the raw regular frame. -/
theorem scalar_corrected_green_identity {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    {V d dp : ℝ → ℝ}
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp ((V x-1/(4*(R-x)^2))*d x) (Icc K T) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (v : Jet K T) (hv : ∀ x : Icc K T, value v x = Real.sqrt (R-K)/Real.sqrt (R-x)*d x)
    (S Shat : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x)
    (hShat : ∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
      (∀ x, Fhalf x = (R-x)^(1/2:ℝ)*F x) ∧
      ∀ x, value (Shat F) x = (R-x)^(-1/2:ℝ)*value (S Fhalf) x)
    (F G : C(Icc K T, ℝ)) (φ ψ P : Jet K T)
    (hφ : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity φ))
      (velocity φ x/(R-x)+V x*value φ x+F x) (Icc K T) (x:ℝ))
    (hψ : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity ψ))
      (velocity ψ x/(R-x)+V x*value ψ x+G x) (Icc K T) (x:ℝ))
    (hP : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity P))
      (velocity P x/(R-x)+V x*value P x) (Icc K T) (x:ℝ))
    (hleft : value φ ⟨K,le_rfl,hKT.le⟩ = value ψ ⟨K,le_rfl,hKT.le⟩)
    (hPleft : value P ⟨K,le_rfl,hKT.le⟩ = 0)
    (hWP : (Real.sqrt (R-T)*value P ⟨T,hKT.le,le_rfl⟩)*dp T-
        (Real.sqrt (R-T)*velocity P ⟨T,hKT.le,le_rfl⟩-
          value P ⟨T,hKT.le,le_rfl⟩/(2*Real.sqrt (R-T)))*d T =
      (Real.sqrt (R-T)*value φ ⟨T,hKT.le,le_rfl⟩)*dp T-
        (Real.sqrt (R-T)*velocity φ ⟨T,hKT.le,le_rfl⟩-
          value φ ⟨T,hKT.le,le_rfl⟩/(2*Real.sqrt (R-T)))*d T)
    (hWψ : (Real.sqrt (R-T)*value ψ ⟨T,hKT.le,le_rfl⟩)*dp T-
        (Real.sqrt (R-T)*velocity ψ ⟨T,hKT.le,le_rfl⟩-
          value ψ ⟨T,hKT.le,le_rfl⟩/(2*Real.sqrt (R-T)))*d T = 0) :
    φ-ψ = P+Shat (F-G) := by
  obtain ⟨Fhalf, hhalf, hShatF⟩ := hShat (F-G)
  have hhalf' : ∀ x, Fhalf x = Real.sqrt (R-x)*(F-G) x := fun x =>
    (hhalf x).trans (by rw [Real.sqrt_eq_rpow])
  have hShatF' : ∀ x, value (Shat (F-G)) x = value (S Fhalf) x/Real.sqrt (R-x) := fun x => by
    rw [hShatF x, neg_div, Real.rpow_neg (sub_nonneg.mpr (x.property.2.trans hTR.le)),
      ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm]
  have hs := conjugated_response_iff_boundary (C := 0) hKT hTR hd hdp hdK hpos v hv
    S Shat hS (F-G) Fhalf hhalf' hShatF' (φ-ψ-P)
  suffices heq : φ-ψ-P = Shat (F-G) by
    exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)
  simp only [zero_smul, zero_add] at hs
  apply hs.mpr
  refine ⟨?_, ⟨IccExtend hKT.le (velocity (φ-ψ-P)),
    fun x => IccExtend_of_mem hKT.le _ x.property, ?_⟩, ?_⟩
  · change value φ ⟨K,le_rfl,hKT.le⟩-value ψ ⟨K,le_rfl,hKT.le⟩-
      value P ⟨K,le_rfl,hKT.le⟩ = 0
    rw [hleft, hPleft, sub_self, sub_zero]
  · simpa only [div_eq_mul_inv, mul_comm] using
      corrected_difference_equation hKT.le (fun x => (R-x)⁻¹) (fun x => V x) F G φ ψ P
        (fun x => by simpa only [div_eq_mul_inv, mul_comm] using hφ x)
        (fun x => by simpa only [div_eq_mul_inv, mul_comm] using hψ x)
        (fun x => by simpa only [div_eq_mul_inv, mul_comm] using hP x)
  · change (Real.sqrt (R-T)*(value φ ⟨T,hKT.le,le_rfl⟩-value ψ ⟨T,hKT.le,le_rfl⟩-
        value P ⟨T,hKT.le,le_rfl⟩))*dp T-
      (Real.sqrt (R-T)*(velocity φ ⟨T,hKT.le,le_rfl⟩-velocity ψ ⟨T,hKT.le,le_rfl⟩-
        velocity P ⟨T,hKT.le,le_rfl⟩)-
      (value φ ⟨T,hKT.le,le_rfl⟩-value ψ ⟨T,hKT.le,le_rfl⟩-
        value P ⟨T,hKT.le,le_rfl⟩)/(2*Real.sqrt (R-T)))*d T = 0
    linear_combination -hWP-hWψ

end GiantVortex.IntervalC1
end
