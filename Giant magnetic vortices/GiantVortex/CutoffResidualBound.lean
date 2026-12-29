module

public import GiantVortex.TruncatedBackgroundMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional ordinary estimate for the exact residual. The canonical
application supplies every integrability, domination, moment and tail input
inside its proof. This is not a source-facing theorem. UNELABORATED. -/

public section

open Set MeasureTheory

namespace GiantVortex.CutoffCancellationOrdinary

open PlanarEnergyIntegrability

theorem cutoff_residual_bound_of_dominating_density
    {a R M c C : ℝ} {f q : ℝ → ℝ}
    (hrho : Integrable (renorm a f))
    (hmoment : Integrable (fun y : ℝ => y * renorm a f y))
    (hq : Integrable q) (hqm : Integrable (fun y : ℝ => |y| * q y))
    (hdom : ∀ y : ℝ, |renorm a f y| ≤ q y)
    (hfull : (∫ y : ℝ, |y| * q y) ≤ C)
    (hleft : (∫ y : ℝ in Iic (-M), q y) ≤ C * Real.exp (-c * M ^ 2))
    (hR : 0 ≤ R) (hM : 0 ≤ M) :
    |(a / 2 * (R - M) ^ 2 + R * (∫ y : ℝ in Ioi (-M), f y) +
        (∫ y : ℝ in Ioi (-M), y * f y)) -
      (a / 2 * R ^ 2 + R * (∫ y : ℝ, renorm a f y))| ≤
        C + C * R * Real.exp (-c * M ^ 2) := by
  have hq0 (y : ℝ) : 0 ≤ q y := (abs_nonneg _).trans (hdom y)
  have hnormMoment : Integrable (fun y : ℝ => |y * renorm a f y|) := by
    simpa only [Real.norm_eq_abs] using hmoment.norm
  have hmomentCompare :
      (∫ y : ℝ in Ioi (-M), |y * renorm a f y|) ≤
        ∫ y : ℝ in Ioi (-M), |y| * q y := by
    apply setIntegral_mono_on hnormMoment.integrableOn hqm.integrableOn
      measurableSet_Ioi
    intro y _hy
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hdom y) (abs_nonneg y)
  have hmomentFull : (∫ y : ℝ in Ioi (-M), |y| * q y) ≤
      ∫ y : ℝ, |y| * q y :=
    setIntegral_le_integral hqm
      (Filter.Eventually.of_forall fun y => mul_nonneg (abs_nonneg y) (hq0 y))
  have hfirst : |∫ y : ℝ in Ioi (-M), y * renorm a f y| ≤ C :=
    abs_integral_le_integral_abs.trans (hmomentCompare.trans (hmomentFull.trans hfull))
  have hmassCompare : (∫ y : ℝ in Iic (-M), |renorm a f y|) ≤
      ∫ y : ℝ in Iic (-M), q y := by
    apply setIntegral_mono_on hrho.abs.integrableOn hq.integrableOn
      measurableSet_Iic
    intro y _hy
    exact hdom y
  have hmass : |∫ y : ℝ in Iic (-M), renorm a f y| ≤
      C * Real.exp (-c * M ^ 2) :=
    abs_integral_le_integral_abs.trans (hmassCompare.trans hleft)
  rw [cutoff_residual_identity hrho hmoment hM]
  calc
    |(∫ y : ℝ in Ioi (-M), y * renorm a f y) -
        R * (∫ y : ℝ in Iic (-M), renorm a f y)| ≤
        |∫ y : ℝ in Ioi (-M), y * renorm a f y| +
          |R * (∫ y : ℝ in Iic (-M), renorm a f y)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sub_le (∫ y : ℝ in Ioi (-M), y * renorm a f y)
          (R * (∫ y : ℝ in Iic (-M), renorm a f y)))
    _ = |∫ y : ℝ in Ioi (-M), y * renorm a f y| +
        R * |∫ y : ℝ in Iic (-M), renorm a f y| := by
      rw [abs_mul, abs_of_nonneg hR]
    _ ≤ C + R * (C * Real.exp (-c * M ^ 2)) :=
      add_le_add hfirst (mul_le_mul_of_nonneg_left hmass hR)
    _ = C + C * R * Real.exp (-c * M ^ 2) := by ring

end GiantVortex.CutoffCancellationOrdinary

end
