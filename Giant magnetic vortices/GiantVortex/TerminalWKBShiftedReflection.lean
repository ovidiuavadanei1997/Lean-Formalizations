module

public import GiantVortex.TerminalWKBBCFReflection
public import GiantVortex.TerminalWKBShiftedKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import GiantVortex.LeftlineModelRowsV1

/-! Exact translation and reflection between the two terminal-Volterra carriers. -/

public section
open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace GiantVortex.TerminalWKB

theorem shifted_integral_eq_reflected (p E : ℝ → ℝ) (L : ℝ)
    (v : Ici L →ᵇ ℝ) (y : Ici L) :
    (∫ t : ℝ in Ici 0, shiftedKernel p E L y (projIci 0 t) * v (projIci L (L + t))) =
      ∫ s : ℝ in Iic (-L), reflectedKernel p E L (-(y : ℝ)) s *
        PrivateVolterraOperator.extend (-L) (reflectedBCF v) s := by
  let g := fun s : ℝ => reflectedKernel p E L (-(y : ℝ)) s *
    PrivateVolterraOperator.extend (-L) (reflectedBCF v) s
  have heq (t : ℝ) (ht : 0 ≤ t) :
      shiftedKernel p E L y (projIci 0 t) * v (projIci L (L + t)) = g (-(L + t)) := by
    simp only [g, shiftedKernel, reflectedKernel, projIci_of_mem (a := (0 : ℝ)) (x := t) ht, neg_neg,
      extend_reflectedBCF v (le_add_of_nonneg_right ht)]
  exact calc
    _ = ∫ t : ℝ in Ici 0, g (-(L + t)) := setIntegral_congr_fun measurableSet_Ici heq
    _ = ∫ s : ℝ in Ici L, g (-s) := by
      simpa only [add_zero] using LeftlineModelRowsV1.integral_Ici_add_left (fun s => g (-s)) L 0
    _ = ∫ s : ℝ in Iic (-L), g s := by
      simpa only [integral_Ici_eq_integral_Ioi] using integral_comp_neg_Ioi L g

end GiantVortex.TerminalWKB
end
