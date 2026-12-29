module

public import GiantVortex.PlanarEnergyLimits
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordinary exact background identities. The polynomial background is
integrated on its actual bounded support. All improper integrability used
here is proved from the explicit ordinary renormalized integrability input.
UNELABORATED. No physical surface-energy scalar is selected. -/

public section

open Set MeasureTheory

namespace GiantVortex.CutoffCancellationOrdinary

open PlanarEnergyIntegrability PlanarEnergyLimits

theorem truncated_first_moment_sub_background {a M : ℝ} {f : ℝ → ℝ}
    (hmoment : Integrable (fun y : ℝ => y * renorm a f y))
    (hM : 0 ≤ M) :
    IntegrableOn (fun y : ℝ => y * f y) (Ioi (-M)) ∧
      (∫ y : ℝ in Ioi (-M), y * f y) =
        -a * M ^ 2 / 2 + ∫ y : ℝ in Ioi (-M), y * renorm a f y := by
  have hinter : Iio (0 : ℝ) ∩ Ioi (-M) = Ioo (-M) 0 := by
    ext y
    simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
    exact and_comm
  have hinter' : Ioi (-M) ∩ Iio (0 : ℝ) = Ioo (-M) 0 := by
    rw [inter_comm, hinter]
  have hbase : IntegrableOn
      ((Iio (0 : ℝ)).indicator (fun y : ℝ => a * y)) (Ioi (-M)) := by
    apply (integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet).2
    rw [hinter]
    exact (continuous_const.mul continuous_id).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hpoint (y : ℝ) : y * f y = y * renorm a f y +
      (Iio (0 : ℝ)).indicator (fun t : ℝ => a * t) y := by
    by_cases hy : y ∈ Iio (0 : ℝ)
    · simp only [renorm, indicator_of_mem hy]
      ring
    · simp only [renorm, indicator_of_notMem hy, sub_zero]
      ring
  have hphysical : IntegrableOn (fun y : ℝ => y * f y) (Ioi (-M)) := by
    apply (hmoment.integrableOn.add hbase).congr_fun _ measurableSet_Ioi
    intro y _hy
    exact (hpoint y).symm
  have hbackground :
      (∫ y : ℝ in Ioi (-M),
        (Iio (0 : ℝ)).indicator (fun t : ℝ => a * t) y) = -a * M ^ 2 / 2 := by
    rw [setIntegral_indicator measurableSet_Iio, hinter']
    calc
      (∫ y : ℝ in Ioo (-M) 0, a * y) = ∫ y : ℝ in (-M)..0, a * y := by
        rw [intervalIntegral.integral_of_le (by linarith only [hM]),
          integral_Ioc_eq_integral_Ioo]
      _ = -a * M ^ 2 / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
  refine ⟨hphysical, ?_⟩
  calc
    (∫ y : ℝ in Ioi (-M), y * f y) =
        ∫ y : ℝ in Ioi (-M),
          y * renorm a f y + (Iio (0 : ℝ)).indicator (fun t : ℝ => a * t) y :=
      setIntegral_congr_fun measurableSet_Ioi (fun y _hy => hpoint y)
    _ = (∫ y : ℝ in Ioi (-M), y * renorm a f y) +
        (∫ y : ℝ in Ioi (-M),
          (Iio (0 : ℝ)).indicator (fun t : ℝ => a * t) y) :=
      integral_add hmoment.integrableOn hbase
    _ = -a * M ^ 2 / 2 + ∫ y : ℝ in Ioi (-M), y * renorm a f y := by
      rw [hbackground]
      ring

theorem cutoff_residual_identity {a R M : ℝ} {f : ℝ → ℝ}
    (hrho : Integrable (renorm a f))
    (hmoment : Integrable (fun y : ℝ => y * renorm a f y))
    (hM : 0 ≤ M) :
    (a / 2 * (R - M) ^ 2 + R * (∫ y : ℝ in Ioi (-M), f y) +
      (∫ y : ℝ in Ioi (-M), y * f y)) -
      (a / 2 * R ^ 2 + R * (∫ y : ℝ, renorm a f y)) =
        (∫ y : ℝ in Ioi (-M), y * renorm a f y) -
          R * (∫ y : ℝ in Iic (-M), renorm a f y) := by
  have hzero := truncated_integral_sub_background hrho hM
  have hsplit := integral_add_compl (s := Iic (-M)) measurableSet_Iic hrho
  simp only [compl_Iic] at hsplit
  have hphysical : (∫ y : ℝ in Ioi (-M), f y) =
      a * M + (∫ y : ℝ, renorm a f y) -
        (∫ y : ℝ in Iic (-M), renorm a f y) := by
    linarith only [hzero, hsplit]
  have hfirst := (truncated_first_moment_sub_background hmoment hM).2
  rw [hphysical, hfirst]
  ring

end GiantVortex.CutoffCancellationOrdinary

end
