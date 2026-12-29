module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import GiantVortex.PrivateWeberActualIntegrals
import Mathlib.Tactic.Ring

/-! Actual half-line integrability and tails under an inverse cubic majorant. -/

public section
open Set MeasureTheory
namespace GiantVortex.CubicTailIntegrals

theorem const_over_cube_integrableOn (C : ℝ) {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun s : ℝ => C / s ^ 3) (Ici M) := by
  change Integrable (fun s : ℝ => C / s ^ 3) (volume.restrict (Ici M))
  exact ((PrivateWeberActualIntegrals.two_over_cube_integrableOn hM).const_mul (C / 2)).congr
    (Filter.Eventually.of_forall (fun s => by ring))

theorem integral_const_over_cube_Ici (C : ℝ) {M : ℝ} (hM : 0 < M) :
    (∫ s : ℝ in Ici M, C / s ^ 3) = C / (2 * M ^ 2) := by
  exact calc
    (∫ s : ℝ in Ici M, C / s ^ 3) = ∫ s : ℝ in Ici M, (C / 2) * (2 / s ^ 3) :=
      setIntegral_congr_fun measurableSet_Ici (fun s _ => by ring)
    _ = (C / 2) * ∫ s : ℝ in Ici M, 2 / s ^ 3 := integral_const_mul _ _
    _ = (C / 2) * (1 / M ^ 2) := congrArg (fun z => (C / 2) * z)
      (PrivateWeberActualIntegrals.integral_two_over_cube_Ici hM)
    _ = C / (2 * M ^ 2) := by ring

theorem integrableOn_of_norm_le_cube {f : ℝ → ℝ} {C M : ℝ} (hM : 0 < M)
    (hf : ContinuousOn f (Ici M)) (hb : ∀ s ∈ Ici M, ‖f s‖ ≤ C / s ^ 3) :
    IntegrableOn f (Ici M) := by
  exact (const_over_cube_integrableOn C hM).mono'
    (hf.aestronglyMeasurable measurableSet_Ici)
    ((ae_restrict_mem measurableSet_Ici).mono (fun s hs => hb s hs))

theorem abs_integral_Ici_le_cube {f : ℝ → ℝ} {C M : ℝ} (hM : 0 < M)
    (hb : ∀ s ∈ Ici M, ‖f s‖ ≤ C / s ^ 3) :
    |∫ s : ℝ in Ici M, f s| ≤ C / (2 * M ^ 2) := by
  simpa only [Real.norm_eq_abs, integral_const_over_cube_Ici C hM] using
    (norm_integral_le_of_norm_le (const_over_cube_integrableOn C hM)
      ((ae_restrict_mem measurableSet_Ici).mono (fun s hs => hb s hs)))

end GiantVortex.CubicTailIntegrals
end
