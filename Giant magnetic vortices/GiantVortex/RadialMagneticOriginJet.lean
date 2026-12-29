module

public import GiantVortex.RadialQuarticOriginDerivative
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1

/-! The actual magnetic remainder has zero right derivative at the physical origin. -/

public section
open Set
namespace GiantVortex.RadialOrigin

theorem magnetic_remainder_hasDerivWithinAt_zero_of_minimum
    {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (ha0 : U.2 0 = 1) :
    let R := radialMagneticRadius hn hβ hU hmin
    HasDerivWithinAt (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) 0 (Ici 0) 0 := by
  have hchar := (radialMagneticRadius_characterization hn hβ hU hmin
    (radialMagneticRadius hn hβ hU hmin)).mpr rfl
  dsimp only
  apply hasDerivWithinAt_zero_of_quartic_remainder ?_ hchar.2
  simp only [ha0, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, sub_self]

end GiantVortex.RadialOrigin
end
