module

public import GiantVortex.ModifiedBesselIRecurrences
public import GiantVortex.ModifiedBesselKRecurrences
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! Constancy on positive arguments of the literal integral Wronskian.
The real-variable integrals are used only as local representatives of the
positive-domain K functions. No normalization of the constant is assumed. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

theorem hasDerivAt_integral_wronskian (x : Ioi (0 : ℝ)) :
    HasDerivAt (fun z : ℝ => z *
      ((∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t)) * I 1 z +
       (∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t)) * I 0 z))
      0 (x : ℝ) := by
  have h := ((hasDerivAt_integral_K_zero x).mul (hasDerivAt_mul_I_one (x : ℝ))).add
    ((hasDerivAt_mul_integral_K_one x).mul (hasDerivAt_I_zero (x : ℝ)))
  convert h using 1
  · funext z
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  · rw [← K_zero_eq_integral, ← K_one_eq_integral]
    ring

theorem integral_wronskian_eq (x y : Ioi (0 : ℝ)) :
    (x : ℝ) *
      ((∫ t in Ioi (0 : ℝ), Real.exp (-(x : ℝ) * Real.cosh t)) * I 1 x +
       (∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-(x : ℝ) * Real.cosh t)) * I 0 x) =
    (y : ℝ) *
      ((∫ t in Ioi (0 : ℝ), Real.exp (-(y : ℝ) * Real.cosh t)) * I 1 y +
       (∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-(y : ℝ) * Real.cosh t)) * I 0 y) := by
  refine isOpen_Ioi.is_const_of_deriv_eq_zero
    (f := fun z : ℝ => z *
      ((∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t)) * I 1 z +
       (∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t)) * I 0 z))
    (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).isPreconnected
    ?_ ?_ x.property y.property
  · intro z hz
    exact (hasDerivAt_integral_wronskian ⟨z, hz⟩).differentiableAt.differentiableWithinAt
  · intro z hz
    exact (hasDerivAt_integral_wronskian ⟨z, hz⟩).deriv

theorem K_I_wronskian_eq (x y : Ioi (0 : ℝ)) :
    (x : ℝ) * (K 0 x * I 1 x + K 1 x * I 0 x) =
      (y : ℝ) * (K 0 y * I 1 y + K 1 y * I 0 y) := by
  simpa only [K_zero_eq_integral, K_one_eq_integral] using integral_wronskian_eq x y

end GiantVortex.ModifiedBessel
end
