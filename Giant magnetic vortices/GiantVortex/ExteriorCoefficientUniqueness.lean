module

public import GiantVortex.ExteriorCoefficientLimits

/-! Uniqueness of the actual coefficient limits on the closed-ray subtype. -/

public section
open Set Filter
namespace GiantVortex

theorem exteriorRay_atTop_neBot (Y : Ioi (0 : ℝ)) :
    NeBot (atTop : Filter (Ici (Y : ℝ))) := inferInstance

theorem exteriorBesselCoefficients_unique (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    {A B A' B' : ℝ} (z : ExteriorC2Space β Y)
    (h : ExteriorBesselCoefficients n hn R A B z)
    (h' : ExteriorBesselCoefficients n hn R A' B' z) :
    A = A' ∧ B = B' := by
  exact ⟨tendsto_nhds_unique h.1 h'.1, tendsto_nhds_unique h.2 h'.2⟩

end GiantVortex
end
