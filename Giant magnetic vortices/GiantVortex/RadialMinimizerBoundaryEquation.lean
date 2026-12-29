module

public import GiantVortex.RadialMinimizerRegularity
public import GiantVortex.BoundaryDifferenceEquation

/-! The boundary difference equation for actual radial minimizers. The center
is arbitrary here; identifying the magnetic radius and uniform bounds is a
separate obligation. -/

public section
namespace GiantVortex.RadialVariation
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem boundary_difference_equation_of_minimum (β : Set.Ioo (0 : ℝ) 4)
    {n : ℕ} {U : (ℝ → ℝ) × (ℝ → ℝ)} {R y : ℝ}
    (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hy : 0 < R + y) :
    let Φ := fun t => U.1 (R + t)
    let Γ := fun t => (n : ℝ) / (R + t) * U.2 (R + t)
    let z : E := WithLp.toLp 2 ![Φ y - (interfaceOrbit β).1 y, Γ y - (interfaceOrbit β).2 y]
    let w : E := WithLp.toLp 2 ![
      deriv (deriv (fun t => Φ t - (interfaceOrbit β).1 t)) y,
      deriv (deriv (fun t => Γ t - (interfaceOrbit β).2 t)) y]
    w - interfaceJacobiPotential β y z =
      GeometricResidualPolynomial.value (R + y)⁻¹
        (WithLp.toLp 2 ![Φ y, Γ y]) (WithLp.toLp 2 ![deriv Φ y, deriv Γ y]) +
      interfaceNonlinearRemainder β y z := by
  obtain ⟨hφ, ha, hEq⟩ := classical_equations_of_minimum hn hU hmin
  exact BoundaryDifferenceEquation.radial_difference_equation β hφ ha hy
    (hEq (R + y) hy).1 (hEq (R + y) hy).2

end GiantVortex.RadialVariation
end
