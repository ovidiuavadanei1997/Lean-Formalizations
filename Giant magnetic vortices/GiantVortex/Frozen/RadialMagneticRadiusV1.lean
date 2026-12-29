module

public import GiantVortex.Frozen.RadialMagneticRadiusExistenceV1

public section
namespace GiantVortex

/-- The unique positive magnetic radius of a full radial minimizer with degree at least two. -/
@[expose] noncomputable def radialMagneticRadius {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) : ℝ :=
  Classical.choose (radialMagneticRadius_existsUnique hn hβ hU hmin)

end GiantVortex
end
