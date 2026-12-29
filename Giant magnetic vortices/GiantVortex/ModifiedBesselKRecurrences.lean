module

public import GiantVortex.ModifiedBesselKBasic
public import GiantVortex.HyperbolicLaplaceBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Order-zero and order-one K recurrences from the literal convergent
integrals. Derivative statements use local integral representatives, and
are asserted only at positive arguments. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

theorem K_zero_eq_integral (x : Ioi (0 : ℝ)) :
    K 0 x = ∫ t in Ioi (0 : ℝ), Real.exp (-(x : ℝ) * Real.cosh t) := by
  simp only [K, zero_mul, Real.cosh_zero, mul_one]

theorem K_one_eq_integral (x : Ioi (0 : ℝ)) :
    K 1 x = ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-(x : ℝ) * Real.cosh t) := by
  simp only [K, mul_comm, mul_one]

theorem moment_two_eq_K_zero_add_K_one_div (x : Ioi (0 : ℝ)) :
    (∫ t in Ioi (0 : ℝ), Real.cosh t ^ 2 * Real.exp (-(x : ℝ) * Real.cosh t)) =
      K 0 x + K 1 x / (x : ℝ) := by
  rw [K_zero_eq_integral, K_one_eq_integral]
  field_simp [x.property.ne']
  simpa only [neg_mul, mul_comm, add_comm] using
    HyperbolicLaplace.moment_recurrence x.property

theorem hasDerivAt_integral_K_zero (x : Ioi (0 : ℝ)) :
    HasDerivAt (fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t))
      (-K 1 x) (x : ℝ) := by
  simpa only [pow_zero, one_mul, Nat.zero_add, pow_one, K_one_eq_integral] using
    HyperbolicLaplace.hasDerivAt_moment x.property 0

theorem hasDerivAt_integral_K_one (x : Ioi (0 : ℝ)) :
    HasDerivAt (fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t))
      (-(K 0 x + K 1 x / (x : ℝ))) (x : ℝ) := by
  simpa only [pow_one, show (1 : ℕ) + 1 = 2 from rfl,
    moment_two_eq_K_zero_add_K_one_div] using
    HyperbolicLaplace.hasDerivAt_moment x.property 1

theorem hasDerivAt_mul_integral_K_one (x : Ioi (0 : ℝ)) :
    HasDerivAt (fun z : ℝ => z *
      ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t))
      (-(x : ℝ) * K 0 x) (x : ℝ) := by
  convert (hasDerivAt_id (x : ℝ)).mul (hasDerivAt_integral_K_one x) using 1
  all_goals simp only [Pi.mul_def, id_eq, one_mul, ← K_one_eq_integral]
  field_simp [x.property.ne']
  ring

end GiantVortex.ModifiedBessel
end
