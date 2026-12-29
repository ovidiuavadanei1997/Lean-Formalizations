module

public import GiantVortex.ModifiedBesselKRecurrences
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Modified Bessel equations for the literal order-zero and order-one
integral representatives, asserted only at positive arguments. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ModifiedBessel

theorem hasDerivAt_deriv_integral_K_zero (x : Ioi (0 : ℝ)) :
    HasDerivAt
      (deriv (fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t)))
      (K 0 x + K 1 x / (x : ℝ)) (x : ℝ) := by
  have heq :
      (deriv (fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t))) =ᶠ[𝓝 (x : ℝ)]
        (fun z : ℝ => -(∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t))) := by
    filter_upwards [Ioi_mem_nhds x.property] with y hy
    exact (hasDerivAt_integral_K_zero ⟨y, hy⟩).deriv.trans
      (congrArg Neg.neg (K_one_eq_integral ⟨y, hy⟩))
  exact ((hasDerivAt_integral_K_one x).neg.congr_deriv (neg_neg _)).congr_of_eventuallyEq heq

theorem hasDerivAt_deriv_integral_K_one (x : Ioi (0 : ℝ)) :
    HasDerivAt
      (deriv (fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t)))
      (K 1 x + K 0 x / (x : ℝ) + 2 * K 1 x / (x : ℝ) ^ 2) (x : ℝ) := by
  have heq :
      (deriv (fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t)))
        =ᶠ[𝓝 (x : ℝ)] (fun z : ℝ =>
          -((∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t)) +
            (∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t)) / z)) := by
    filter_upwards [Ioi_mem_nhds x.property] with y hy
    simpa only [K_zero_eq_integral, K_one_eq_integral] using
      (hasDerivAt_integral_K_one ⟨y, hy⟩).deriv
  have hd := ((hasDerivAt_integral_K_zero x).add
    ((hasDerivAt_integral_K_one x).div (hasDerivAt_id (x : ℝ)) x.property.ne')).neg
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq heq
  simp only [id_eq, mul_one, ← K_one_eq_integral]
  field_simp [x.property.ne']
  ring

theorem integral_K_zero_bessel_ode (x : Ioi (0 : ℝ)) :
    let M0 : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t)
    (x : ℝ) ^ 2 * deriv (deriv M0) x + (x : ℝ) * deriv M0 x - (x : ℝ) ^ 2 * M0 x = 0 := by
  dsimp only
  rw [(hasDerivAt_deriv_integral_K_zero x).deriv, (hasDerivAt_integral_K_zero x).deriv,
    ← K_zero_eq_integral]
  field_simp [x.property.ne']
  ring

theorem integral_K_one_bessel_ode (x : Ioi (0 : ℝ)) :
    let M1 : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t)
    (x : ℝ) ^ 2 * deriv (deriv M1) x + (x : ℝ) * deriv M1 x -
      ((x : ℝ) ^ 2 + 1) * M1 x = 0 := by
  dsimp only
  rw [(hasDerivAt_deriv_integral_K_one x).deriv, (hasDerivAt_integral_K_one x).deriv,
    ← K_one_eq_integral]
  field_simp [x.property.ne']
  ring

end GiantVortex.ModifiedBessel
end
