module

public import GiantVortex.PhysicalGreenDifferenceCalculus
public import GiantVortex.ContinuousIntervalGaugeResponse

/-! Magnetic Green uniqueness after subtracting the terminal-data correction. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.IntervalC1

/-- The uncorrected magnetic inputs supply the forcing; only their linear
boundary problem is corrected. No norm or smallness hypothesis is needed. -/
theorem magnetic_corrected_green_identity {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (M : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hM : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (M F) x = ∫ s in (x:ℝ)..T, ((s-x)-(s-x)^2/(2*(R-x)))*IccExtend hKT.le F s)
    (F G : C(Icc K T, ℝ)) (H k P : Jet K T)
    (hH : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity H))
      (velocity H x/(R-x)+value H x/(R-x)^2+F x) (Icc K T) (x:ℝ))
    (hk : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity k))
      (velocity k x/(R-x)+value k x/(R-x)^2+G x) (Icc K T) (x:ℝ))
    (hP : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity P))
      (velocity P x/(R-x)+value P x/(R-x)^2) (Icc K T) (x:ℝ))
    (hPT : value P ⟨T,hKT.le,le_rfl⟩ = value H ⟨T,hKT.le,le_rfl⟩)
    (hPpT : velocity P ⟨T,hKT.le,le_rfl⟩ = velocity H ⟨T,hKT.le,le_rfl⟩)
    (hkT : value k ⟨T,hKT.le,le_rfl⟩ = 0)
    (hkpT : velocity k ⟨T,hKT.le,le_rfl⟩ = 0) :
    H-k = P+M (F-G) := by
  have hMeq : M (F-G) = ContinuousIntervalGaugeResponse.linearMap hKT hTR (F-G) :=
    ext_value hKT (fun x => (hM (F-G) x).trans
      (ContinuousIntervalGaugeResponse.value_linearMap hKT hTR (F-G) x).symm)
  suffices heq : H-k-P = ContinuousIntervalGaugeResponse.linearMap hKT hTR (F-G) by
    exact (sub_eq_iff_eq_add.mp (heq.trans hMeq.symm)).trans (add_comm _ _)
  apply ContinuousIntervalGaugeResponse.eq_linearMap_of_equation hKT hTR (F-G) (H-k-P)
  · simpa only [div_eq_mul_inv, mul_comm] using
      corrected_difference_equation hKT.le (fun x => (R-x)⁻¹) (fun x => ((R-x)^2)⁻¹) F G H k P
        (fun x => by simpa only [div_eq_mul_inv, mul_comm] using hH x)
        (fun x => by simpa only [div_eq_mul_inv, mul_comm] using hk x)
        (fun x => by simpa only [div_eq_mul_inv, mul_comm] using hP x)
  · change value H ⟨T,hKT.le,le_rfl⟩-value k ⟨T,hKT.le,le_rfl⟩-
      value P ⟨T,hKT.le,le_rfl⟩ = 0
    rw [hPT, hkT, sub_zero, sub_self]
  · change velocity H ⟨T,hKT.le,le_rfl⟩-velocity k ⟨T,hKT.le,le_rfl⟩-
      velocity P ⟨T,hKT.le,le_rfl⟩ = 0
    rw [hPpT, hkpT, sub_zero, sub_self]

end GiantVortex.IntervalC1
end
