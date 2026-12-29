module

public import GiantVortex.PlanarEnergyIntegrability
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A generic bridge from an integrable renormalized density to the manuscript's
one-sided truncated integral. Only the two generic ordinary lemmas
are included; the canonical source-object well-definedness goal is excluded.
Unelaborated proof source; no compiler has been invoked. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PlanarEnergyLimits

open PlanarEnergyLocal PlanarEnergyIntegrability

theorem truncated_integral_sub_background {a L : ℝ} {f : ℝ → ℝ}
    (hrho : Integrable (renorm a f)) (hL : 0 ≤ L) :
    (∫ y : ℝ in Ioi (-L), f y) - a * L =
      ∫ y : ℝ in Ioi (-L), renorm a f y := by
  have hinter : Iio (0 : ℝ) ∩ Ioi (-L) = Ioo (-L) 0 := by
    ext y
    simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
    exact and_comm
  have hinter' : Ioi (-L) ∩ Iio (0 : ℝ) = Ioo (-L) 0 := by
    rw [inter_comm, hinter]
  have hbase : IntegrableOn
      ((Iio (0 : ℝ)).indicator (fun _ : ℝ => a)) (Ioi (-L)) := by
    apply (integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet).2
    rw [hinter]
    exact integrableOn_const measure_Ioo_lt_top.ne
  have hf : IntegrableOn f (Ioi (-L)) := by
    apply (hrho.integrableOn.add hbase).congr_fun _ measurableSet_Ioi
    intro y _hy
    simp only [Pi.add_apply, renorm, sub_add_cancel]
  have hvalue :
      (∫ y : ℝ in Ioi (-L), (Iio (0 : ℝ)).indicator (fun _ : ℝ => a) y) =
        a * L := by
    rw [setIntegral_indicator measurableSet_Iio, hinter', setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith : -L ≤ (0 : ℝ)), smul_eq_mul]
    ring
  rw [← hvalue]
  exact (integral_sub hf hbase).symm

theorem source_truncation_tendsto_of_integrable_renorm
    {a : ℝ} {f : ℝ → ℝ} (hrho : Integrable (renorm a f)) :
    Tendsto (fun L : ℝ => (∫ y : ℝ in Ioi (-L), f y) - a * L)
      atTop (𝓝 (∫ y : ℝ, renorm a f y)) := by
  have hcover : AECover (volume : Measure ℝ) atTop
      (fun L : ℝ => Ioi (-L)) := aecover_Ioi tendsto_neg_atTop_atBot
  have hlim := hcover.integral_tendsto_of_countably_generated hrho
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  exact (truncated_integral_sub_background hrho hL).symm

end GiantVortex.PlanarEnergyLimits

end

