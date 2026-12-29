module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Private companion work for the magnetic Green operator. This file does not
implement or shadow the separately assigned `green_integrable_jets` target.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.LeftlineMagneticGreenCompanion

theorem green_kernel_integrableOn
    {b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Iic b))
    (hth : IntegrableOn (fun t : ℝ => t * h t) (Iic b))
    {x : ℝ} (hx : x ≤ b) :
    IntegrableOn (fun t : ℝ => (x - t) * h t) (Iic x) := by
  have hhx := hh.mono_set (Iic_subset_Iic.mpr hx)
  have hthx := hth.mono_set (Iic_subset_Iic.mpr hx)
  have heq : (fun t : ℝ => (x - t) * h t) =
      (fun t : ℝ => x * h t - t * h t) := by
    funext t
    ring
  rw [heq]
  exact (hhx.const_mul x).sub hthx

theorem green_factorization
    {b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Iic b))
    (hth : IntegrableOn (fun t : ℝ => t * h t) (Iic b))
    {x : ℝ} (hx : x ≤ b) :
    (∫ t : ℝ in Iic x, (x - t) * h t) =
      x * (∫ t : ℝ in Iic x, h t) -
        ∫ t : ℝ in Iic x, t * h t := by
  have hhx := hh.mono_set (Iic_subset_Iic.mpr hx)
  have hthx := hth.mono_set (Iic_subset_Iic.mpr hx)
  have hxh : IntegrableOn (fun t : ℝ => x * h t) (Iic x) :=
    hhx.const_mul x
  have heq : (fun t : ℝ => (x - t) * h t) =
      (fun t : ℝ => x * h t - t * h t) := by
    funext t
    ring
  rw [heq, integral_sub hxh hthx, integral_const_mul]

theorem cumulative_tendsto_zero
    {b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Iic b)) :
    Tendsto (fun x : ℝ => ∫ t : ℝ in Iic x, h t) atBot (𝓝 0) := by
  have ht := intervalIntegral_tendsto_integral_Iic b hh
    (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot)
  have hsub :
      Tendsto
        (fun x : ℝ => (∫ t : ℝ in Iic b, h t) - ∫ t : ℝ in x..b, h t)
        atBot
        (𝓝 ((∫ t : ℝ in Iic b, h t) - ∫ t : ℝ in Iic b, h t)) :=
    tendsto_const_nhds.sub ht
  have hzero :
      Tendsto
        (fun x : ℝ => (∫ t : ℝ in Iic b, h t) - ∫ t : ℝ in x..b, h t)
        atBot (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using hsub
  have heq :
      (fun x : ℝ => ∫ t : ℝ in Iic x, h t) =ᶠ[atBot]
        (fun x : ℝ => (∫ t : ℝ in Iic b, h t) - ∫ t : ℝ in x..b, h t) := by
    filter_upwards [eventually_le_atBot b] with x hx
    have hhx := hh.mono_set (Iic_subset_Iic.mpr hx)
    have hid := intervalIntegral.integral_Iic_sub_Iic hhx hh
    linarith only [hid]
  exact (tendsto_congr' heq).mpr hzero

theorem norm_green_le_moment_tail
    {b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Iic b))
    (hth : IntegrableOn (fun t : ℝ => t * h t) (Iic b))
    {x : ℝ} (hx : x ≤ b) (hx0 : x ≤ 0) :
    |∫ t : ℝ in Iic x, (x - t) * h t| ≤
      ∫ t : ℝ in Iic x, |t * h t| := by
  have hg := green_kernel_integrableOn hh hth hx
  have hmx := (hth.mono_set (Iic_subset_Iic.mpr hx)).abs
  calc
    |∫ t : ℝ in Iic x, (x - t) * h t| ≤
        ∫ t : ℝ in Iic x, |(x - t) * h t| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm
          (μ := volume.restrict (Iic x)) (fun t : ℝ => (x - t) * h t))
    _ ≤ ∫ t : ℝ in Iic x, |t * h t| := by
      apply setIntegral_mono_on hg.abs hmx measurableSet_Iic
      intro t ht
      have ht0 : t ≤ 0 := le_trans ht hx0
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht), abs_of_nonpos ht0]
      exact mul_le_mul_of_nonneg_right (by linarith only [hx0]) (abs_nonneg (h t))

theorem green_tendsto_zero
    {b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Iic b))
    (hth : IntegrableOn (fun t : ℝ => t * h t) (Iic b)) :
    Tendsto (fun x : ℝ => ∫ t : ℝ in Iic x, (x - t) * h t)
      atBot (𝓝 0) := by
  have hm : IntegrableOn (fun t : ℝ => |t * h t|) (Iic b) := hth.abs
  have htail := cumulative_tendsto_zero hm
  have hbound : ∀ᶠ x : ℝ in atBot,
      ‖∫ t : ℝ in Iic x, (x - t) * h t‖ ≤
        ∫ t : ℝ in Iic x, |t * h t| := by
    filter_upwards [eventually_le_atBot b, eventually_le_atBot (0 : ℝ)] with x hx hx0
    simpa only [Real.norm_eq_abs] using norm_green_le_moment_tail hh hth hx hx0
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound htail

end GiantVortex.LeftlineMagneticGreenCompanion

end
