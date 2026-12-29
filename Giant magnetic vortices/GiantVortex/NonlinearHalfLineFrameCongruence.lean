module

public import GiantVortex.ScalarHalfLineFrameCongruence
public import GiantVortex.HalfLineNonlinearGaussianEnvelope

/-! Transfer a literal nonlinear half-line equation between representatives
of the same normalized frame on its actual ray. -/

public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

theorem nonlinear_halfLine_fixedPoint_frame_congr {K β C : ℝ} {d e : ℝ → ℝ}
    (he : EqOn d e (Ici K)) (G φ h : C(Ici K,ℝ))
    (hfix : ∀ x : Ici K, φ x = C*d x+
      ScalarHalfLine.response d (companion d K)
        (HalfLineC1.extend (scalarSourceMap β G φ h)) K x ∧
      h x = ∫ s in Ici (x:ℝ),(s-x)*HalfLineC1.extend (magneticSourceMap G φ h) s) :
    ∀ x : Ici K, φ x = C*e x+
      ScalarHalfLine.response e (companion e K)
        (HalfLineC1.extend (scalarSourceMap β G φ h)) K x ∧
      h x = ∫ s in Ici (x:ℝ),(s-x)*HalfLineC1.extend (magneticSourceMap G φ h) s := by
  intro x
  have hh := hfix x
  rw [he x.property,ScalarHalfLine.response_eq_of_frame_eqOn he x.property] at hh
  exact hh

end GiantVortex.NonlinearLeft
end
