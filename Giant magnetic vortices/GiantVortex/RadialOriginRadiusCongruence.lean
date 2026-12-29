module

public import GiantVortex.RadialPositiveRayCongruence
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1

/-! Endpoint-only representative congruence; ordinary infrastructure. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOriginNormalization

theorem radialMagneticRadius_eq_of_eqOn_positive {n : ℕ} {β : ℝ}
    {U V : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hminU : ∀ Z, RadialAdmissible n β Z →
      radialEnergy n β U ≤ radialEnergy n β Z)
    (hV : RadialAdmissible n β V)
    (hminV : ∀ Z, RadialAdmissible n β Z →
      radialEnergy n β V ≤ radialEnergy n β Z)
    (hφ : EqOn U.1 V.1 (Ioi 0)) (ha : EqOn U.2 V.2 (Ioi 0)) :
    radialMagneticRadius hn hβ hU hminU =
      radialMagneticRadius hn hβ hV hminV := by
  let R := radialMagneticRadius hn hβ hU hminU
  have hchar := (radialMagneticRadius_characterization hn hβ hU hminU R).mpr rfl
  have hpair : EqOn (fun r => (U.1 r, U.2 r)) (fun r => (V.1 r, V.2 r)) (Ioi 0) := fun r hr => Prod.ext (hφ hr) (ha hr)
  have hae : U.2 =ᶠ[𝓝[>] (0 : ℝ)] V.2 := hpair.eventuallyEq_nhdsWithin.mono (fun r hr => congrArg Prod.snd hr)
  have hrem : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)] (fun r => V.2 r - (1 - r ^ 2 / R ^ 2)) := hae.mono (fun r hr => congrArg (fun a : ℝ => a - (1 - r ^ 2 / R ^ 2)) hr)
  exact (radialMagneticRadius_characterization hn hβ hV hminV R).mp ⟨hchar.1, hchar.2.congr' hrem Filter.EventuallyEq.rfl⟩

end GiantVortex.RadialOriginNormalization
end
