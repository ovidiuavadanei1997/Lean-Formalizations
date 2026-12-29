module

import GiantVortex.Internal.ExteriorBesselProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.ExteriorEquations
public import GiantVortex.ExteriorVolterraRelation
public import GiantVortex.ExteriorCoefficientLimits
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected

public section
open Set
namespace GiantVortex

/-- Proposition 8.2: uniform contraction for bounded prescribed shifted
amplitudes, unrestricted finite-norm uniqueness, and the physical radial
tail with its positive Wronskian coefficients. -/
theorem exterior_bessel :
∀ (J : Set (Ioo (0 : ℝ) 4)), IsCompact J → OrdConnected J →
  ∃ Cphys : ℝ, 0 < Cphys ∧
    ∀ S : Set (ℝ × ℝ), Bornology.IsBounded S →
      ∃ Y₀ : Ioi (0 : ℝ), ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∃ ballRadius : ℝ, 0 < ballRadius ∧ ∃ κ : NNReal, κ < 1 ∧
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
            ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
              ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                let hn₀ : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (hN.trans hn)
                let R₀ := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                let R : Ioi (0 : ℝ) := ⟨R₀,
                  ((radialMagneticRadius_characterization (hN.trans hn) β.property.1
                    hU hmin R₀).mpr rfl).1⟩
                ∀ Y : Ioi (0 : ℝ), (Y₀ : ℝ) ≤ (Y : ℝ) →
                  let E := ExteriorC2Space β Y
                  let ball := Metric.closedBall (0 : E) ballRadius
                  ∃ T : ℝ → ℝ → E → E,
                    (∀ Ahat Bhat : ℝ, ∀ z : E,
                      ExteriorVolterraRelation n hn₀ R
                        (exteriorMagneticCoefficient n hn₀ R Ahat)
                        (exteriorScalarCoefficient β R Bhat) z (T Ahat Bhat z)) ∧
                    (∀ Ahat Bhat : ℝ,
                      ((Ahat, Bhat) ∈ S ∨ |Ahat| + |Bhat| ≤ Cphys) →
                      MapsTo (T Ahat Bhat) ball ball ∧ LipschitzOnWith κ (T Ahat Bhat) ball ∧
                        ∃ z : E, z ∈ ball ∧ T Ahat Bhat z = z ∧ ExteriorEquations R z ∧
                          ExteriorBesselCoefficients n hn₀ R
                            (exteriorMagneticCoefficient n hn₀ R Ahat)
                            (exteriorScalarCoefficient β R Bhat) z) ∧
                    (∀ A B : ℝ, ∀ z w : E,
                      ExteriorEquations R z → ExteriorBesselCoefficients n hn₀ R A B z →
                      ExteriorEquations R w → ExteriorBesselCoefficients n hn₀ R A B w → z = w) ∧
                    ∃ Ahat Bhat : ℝ, ∃ z : E,
                      0 < exteriorMagneticCoefficient n hn₀ R Ahat ∧
                      0 < exteriorScalarCoefficient β R Bhat ∧
                      |Ahat| + |Bhat| ≤ Cphys ∧ z ∈ ball ∧ T Ahat Bhat z = z ∧
                      ExteriorEquations R z ∧
                      ExteriorBesselCoefficients n hn₀ R
                        (exteriorMagneticCoefficient n hn₀ R Ahat)
                        (exteriorScalarCoefficient β R Bhat) z ∧
                      ∀ y : Ici (Y : ℝ),
                        PairedHalfLineC2.fieldG z 0 y =
                          (n : ℝ) / ((R : ℝ) + (y : ℝ)) * U.2 ((R : ℝ) + (y : ℝ)) ∧
                        PairedHalfLineC2.fieldH z 0 y = 1 - U.1 ((R : ℝ) + (y : ℝ)) :=

by exact GiantVortex.Internal.exterior_bessel_v1

end GiantVortex
end

