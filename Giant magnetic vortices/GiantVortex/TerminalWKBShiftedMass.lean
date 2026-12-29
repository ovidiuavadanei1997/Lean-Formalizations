module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import GiantVortex.LeftlineModelRowsV1
import Mathlib.Tactic.Ring

/-! Exact mass of the common shifted cubic terminal-kernel majorant. -/

public section
open Set MeasureTheory
namespace GiantVortex.TerminalWKB

theorem shifted_cubic_integrableOn (C : ℝ) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun t : ℝ => (C / 2) / (L + t) ^ 3) (Ici 0) := by
  change Integrable (fun t : ℝ => (C / 2) / (L + t) ^ 3) (volume.restrict (Ici 0))
  exact (LeftlineModelRowsV1.shifted_cubic_majorant (B := C / 4) hL (le_refl (0 : ℝ))).1.congr
    (Filter.Eventually.of_forall (fun t => by ring))

theorem integral_shifted_cubic (C : ℝ) {L : ℝ} (hL : 0 < L) :
    (∫ t : ℝ in Ici 0, (C / 2) / (L + t) ^ 3) = C / (4 * L ^ 2) := by
  exact calc
    (∫ t : ℝ in Ici 0, (C / 2) / (L + t) ^ 3) =
        ∫ t : ℝ in Ici 0, 2 * (C / 4) / (L + t) ^ 3 :=
      setIntegral_congr_fun measurableSet_Ici (fun t _ => by ring)
    _ = (C / 4) / (L + 0) ^ 2 :=
      (LeftlineModelRowsV1.shifted_cubic_majorant (B := C / 4) hL (le_refl (0 : ℝ))).2
    _ = C / (4 * L ^ 2) := by ring

theorem integral_abs_shifted_cubic {C L : ℝ} (hC : 0 ≤ C) (hL : 0 < L) :
    (∫ t : ℝ in Ici 0, |(C / 2) / (L + t) ^ 3|) = C / (4 * L ^ 2) := by
  exact (setIntegral_congr_fun measurableSet_Ici (fun t ht =>
    abs_of_nonneg (div_nonneg (div_nonneg hC zero_le_two)
      (pow_nonneg (add_nonneg hL.le ht) 3)))).trans (integral_shifted_cubic C hL)

end GiantVortex.TerminalWKB
end
