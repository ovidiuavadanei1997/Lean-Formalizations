module

public import GiantVortex.InterfaceNonlinearExpansion
public import GiantVortex.GeometricResidualPolynomial
public import GiantVortex.RadialTranslatedEquations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Subtraction of the canonical interface from a classical translated solution.
The translated ODEs remain explicit inputs; this is the algebraic part of
the boundary residual argument, not a theorem about all radial minimizers. -/

public section
namespace GiantVortex.BoundaryDifferenceEquation
local notation "P" => Set.Ioo (0 : ℝ) 4
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem difference_equation (β : P) {Φ Γ : ℝ → ℝ} {R y : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ y) (hΓ : ContDiffAt ℝ 2 Γ y)
    (hscalar : deriv (deriv Φ) y + (R + y)⁻¹ * deriv Φ y =
      Γ y ^ 2 * Φ y + (β : ℝ) * Φ y * (Φ y ^ 2 - 1))
    (hgauge : deriv (deriv Γ) y + (R + y)⁻¹ * deriv Γ y - (R + y)⁻¹ ^ 2 * Γ y =
      2 * Γ y * Φ y ^ 2) :
    let z : E := WithLp.toLp 2 ![Φ y - (interfaceOrbit β).1 y, Γ y - (interfaceOrbit β).2 y]
    let a : E := WithLp.toLp 2 ![
      deriv (deriv (fun t => Φ t - (interfaceOrbit β).1 t)) y,
      deriv (deriv (fun t => Γ t - (interfaceOrbit β).2 t)) y]
    a - interfaceJacobiPotential β y z =
      GeometricResidualPolynomial.value (R + y)⁻¹
        (WithLp.toLp 2 ![Φ y, Γ y]) (WithLp.toLp 2 ![deriv Φ y, deriv Γ y]) +
      interfaceNonlinearRemainder β y z := by
  intro z a
  have hs : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hdΦ : deriv (deriv (fun t => Φ t - (interfaceOrbit β).1 t)) y =
      deriv (deriv Φ) y - deriv (deriv (interfaceOrbit β).1) y := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      iteratedDeriv_fun_sub hΦ hs.1.contDiffAt
  have hdΓ : deriv (deriv (fun t => Γ t - (interfaceOrbit β).2 t)) y =
      deriv (deriv Γ) y - deriv (deriv (interfaceOrbit β).2) y := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      iteratedDeriv_fun_sub hΓ hs.2.1.contDiffAt
  apply sub_eq_iff_eq_add.mp
  rw [← InterfaceRemainder.interface_expansion]
  ext i
  fin_cases i
  · change deriv (deriv (interfaceOrbit β).1) y +
        deriv (deriv (fun t => Φ t - (interfaceOrbit β).1 t)) y -
        ((interfaceOrbit β).2 y + (Γ y - (interfaceOrbit β).2 y)) ^ 2 *
          ((interfaceOrbit β).1 y + (Φ y - (interfaceOrbit β).1 y)) -
        (β : ℝ) * ((interfaceOrbit β).1 y + (Φ y - (interfaceOrbit β).1 y)) *
          (((interfaceOrbit β).1 y + (Φ y - (interfaceOrbit β).1 y)) ^ 2 - 1) =
      -(R + y)⁻¹ * deriv Φ y
    rw [hdΦ]
    simp only [← add_sub_assoc, add_sub_cancel_left]
    linarith only [hscalar]
  · change deriv (deriv (interfaceOrbit β).2) y +
        deriv (deriv (fun t => Γ t - (interfaceOrbit β).2 t)) y -
        2 * ((interfaceOrbit β).2 y + (Γ y - (interfaceOrbit β).2 y)) *
          ((interfaceOrbit β).1 y + (Φ y - (interfaceOrbit β).1 y)) ^ 2 =
      -(R + y)⁻¹ * deriv Γ y + (R + y)⁻¹ ^ 2 * Γ y
    rw [hdΓ]
    simp only [← add_sub_assoc, add_sub_cancel_left]
    linarith only [hgauge]

/-- The exact identity for the manuscript's translated radial profiles, obtained
from the unshifted equations and the canonical interface equations. -/
theorem radial_difference_equation (β : P) {φ a : ℝ → ℝ} {n R y : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0)) (ha : ContDiffOn ℝ 2 a (Set.Ioi 0))
    (hy : 0 < R + y)
    (hscalar : deriv (deriv φ) (R + y) + (R + y)⁻¹ * deriv φ (R + y) =
      n ^ 2 / (R + y) ^ 2 * (a (R + y)) ^ 2 * φ (R + y) +
        (β : ℝ) * φ (R + y) * ((φ (R + y)) ^ 2 - 1))
    (hgauge : deriv (deriv a) (R + y) - (R + y)⁻¹ * deriv a (R + y) =
      2 * a (R + y) * (φ (R + y)) ^ 2) :
    let Φ := fun t => φ (R + t)
    let Γ := fun t => n / (R + t) * a (R + t)
    let z : E := WithLp.toLp 2 ![Φ y - (interfaceOrbit β).1 y, Γ y - (interfaceOrbit β).2 y]
    let w : E := WithLp.toLp 2 ![
      deriv (deriv (fun t => Φ t - (interfaceOrbit β).1 t)) y,
      deriv (deriv (fun t => Γ t - (interfaceOrbit β).2 t)) y]
    w - interfaceJacobiPotential β y z =
      GeometricResidualPolynomial.value (R + y)⁻¹
        (WithLp.toLp 2 ![Φ y, Γ y]) (WithLp.toLp 2 ![deriv Φ y, deriv Γ y]) +
      interfaceNonlinearRemainder β y z :=
  difference_equation β
    (RadialTranslationCalculus.contDiffAt_translate hφ hy)
    (RadialTranslationCalculus.contDiffAt_weighted_translate ha hy)
    (RadialTranslationCalculus.translated_scalar_equation hφ hy hscalar)
    (RadialTranslationCalculus.translated_gauge_equation ha hy hgauge)

end GiantVortex.BoundaryDifferenceEquation
end
