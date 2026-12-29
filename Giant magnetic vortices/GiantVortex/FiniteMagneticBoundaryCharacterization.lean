module

public import GiantVortex.ContinuousIntervalGaugeResponse
public import GiantVortex.EmptyCoreHomogeneousEquation

/-! The magnetic response is exactly the translated equation with both terminal jets zero. -/

public section
open Set MeasureTheory
namespace GiantVortex.IntervalC1

theorem magnetic_response_iff_boundary {K T R N : ℝ} (hKT : K < T) (hTR : T < R)
    (M : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hM : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (M F) x = ∫ s in (x:ℝ)..T, ((s-x)-(s-x)^2/(2*(R-x)))*IccExtend hKT.le F s)
    (F : C(Icc K T, ℝ)) (z : Jet K T) :
    let G := fun x => N/(R-x)-N*(R-x)/R^2
    let Gp := fun x => N/(R-x)^2+N/R^2
    z = M F ↔
    ((∃ q : ℝ → ℝ, (∀ x : Icc K T, q x = Gp x+velocity z x) ∧
        ∀ x : Icc K T, HasDerivWithinAt q
          ((Gp x+velocity z x)/(R-x)+(G x+value z x)/(R-x)^2+F x) (Icc K T) (x:ℝ)) ∧
      value z ⟨T,hKT.le,le_rfl⟩ = 0 ∧ velocity z ⟨T,hKT.le,le_rfl⟩ = 0) := by
  intro G Gp
  have hMeq : M F = ContinuousIntervalGaugeResponse.linearMap hKT hTR F :=
    ext_value hKT (fun x => (hM F x).trans
      (ContinuousIntervalGaugeResponse.value_linearMap hKT hTR F x).symm)
  have hGp : ∀ x : Icc K T, HasDerivWithinAt Gp
      (Gp x/(R-x)+G x/(R-x)^2) (Icc K T) (x:ℝ) := fun x =>
    (EmptyCore.gauge_jet_hasDerivAt N R x (sub_pos.mpr (x.property.2.trans_lt hTR)).ne').hasDerivWithinAt
  rw [hMeq]
  constructor
  · rintro rfl
    refine ⟨⟨fun t => Gp t+IccExtend hKT.le
        (velocity (ContinuousIntervalGaugeResponse.linearMap hKT hTR F)) t,
      fun x => congrArg (Gp x+·) (IccExtend_of_mem hKT.le _ x.property), fun x => ?_⟩,
      ContinuousIntervalGaugeResponse.value_terminal hKT hTR F,
      ContinuousIntervalGaugeResponse.velocity_terminal hKT hTR F⟩
    apply ((hGp x).add (ContinuousIntervalGaugeResponse.hasDerivWithinAt_velocity hKT hTR F x)).congr_deriv
    ring
  · rintro ⟨⟨q, hq, hdq⟩, hz, hzp⟩
    apply ContinuousIntervalGaugeResponse.eq_linearMap_of_equation hKT hTR F z _ hz hzp
    intro x
    have hd := ((hdq x).sub (hGp x)).congr_deriv (show
      ((Gp x+velocity z x)/(R-x)+(G x+value z x)/(R-x)^2+F x)-
        (Gp x/(R-x)+G x/(R-x)^2) =
          velocity z x/(R-x)+value z x/(R-x)^2+F x from by ring)
    exact hd.congr_of_mem (fun t ht => (IccExtend_of_mem hKT.le (velocity z) ht).trans
      (by dsimp only [Pi.sub_apply]; rw [hq ⟨t,ht⟩]; ring)) x.property

end GiantVortex.IntervalC1
end
