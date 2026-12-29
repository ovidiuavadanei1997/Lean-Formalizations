module

public import GiantVortex.EmptyCoreCoefficientCalculus

/-! The empty-core magnetic background satisfies the exact translated equation. -/

public section
namespace GiantVortex.EmptyCore

theorem gauge_jet_hasDerivAt (N R x : ℝ) (hu : R-x ≠ 0) :
    HasDerivAt (fun t => N/(R-t)^2+N/R^2)
      ((N/(R-x)^2+N/R^2)/(R-x)+(N/(R-x)-N*(R-x)/R^2)/(R-x)^2) x := by
  have h := ((hasDerivAt_const x N).div
    (((hasDerivAt_id x).const_sub R).pow 2) (pow_ne_zero 2 hu)).add_const (N/R^2)
  apply h.congr_deriv
  dsimp
  field_simp [hu]
  ring

end GiantVortex.EmptyCore
end
