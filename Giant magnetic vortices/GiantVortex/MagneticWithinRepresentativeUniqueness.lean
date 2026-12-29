module

public import GiantVortex.ContinuousIntervalGaugeResponse
public import GiantVortex.ContinuousIntervalMixedInverse

/-! The literal magnetic inverse is unique for the full representative-based
second-derivative class appearing in the manuscript's joint statement. -/

public section
open Set
namespace GiantVortex.ContinuousIntervalGaugeResponse
open IntervalC1

theorem eq_linearMap_of_within_second {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (F : C(Icc K T, ℝ)) (z : Jet K T)
    (hsecond : ∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity z x) ∧
      ∀ x : Icc K T, HasDerivWithinAt g
        (velocity z x/(R-x)+value z x/(R-x)^2+F x) (Icc K T) (x : ℝ))
    (hz : value z ⟨T, hKT.le, le_rfl⟩ = 0)
    (hzp : velocity z ⟨T, hKT.le, le_rfl⟩ = 0) : z = linearMap hKT hTR F :=
  hsecond.elim (fun _g hg => eq_linearMap_of_equation hKT hTR F z
    (ContinuousIntervalMixedInverse.hasDerivWithinAt_velocity_of_rep hKT.le z hg.1 hg.2) hz hzp)

end GiantVortex.ContinuousIntervalGaugeResponse
end
