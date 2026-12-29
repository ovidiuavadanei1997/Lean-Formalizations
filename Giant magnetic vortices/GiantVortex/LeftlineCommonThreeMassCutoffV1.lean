module

public import GiantVortex.PrivateGaussianMomentsBounds
import Mathlib.Tactic.NormNum

/-! A single numerical output cutoff controls all three actual tail masses.
The constants and floor are fixed before the cutoff; no parameter, state,
operator, smallness assumption or nonempty parameter set is supplied. -/

public section

open Real Set Filter
open scoped Topology

namespace GiantVortex.SourceTailDataAssembly

open PrivateGaussianMoments

theorem exists_common_three_mass_cutoff {δ : ℝ} (hδ : 0 < δ)
    (A0 A3 B floor : ℝ) :
    ∃ Y0 : ℝ, floor ≤ Y0 ∧ 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      A0 * zeroth 0 δ Y ≤ (1 / 4 : ℝ) ∧
      A3 * zeroth 3 δ Y ≤ (1 / 4 : ℝ) ∧
      B * exp (-δ * Y ^ 2) ≤ (1 / 4 : ℝ) := by
  have h0 : Tendsto (fun Y : ℝ => A0 * zeroth 0 δ Y) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (zeroth_tendsto_zero 0 hδ).const_mul A0
  have h3 : Tendsto (fun Y : ℝ => A3 * zeroth 3 δ Y) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (zeroth_tendsto_zero 3 hδ).const_mul A3
  have hB : Tendsto (fun Y : ℝ => B * exp (-δ * Y ^ 2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [density, Real.rpow_zero, one_mul, mul_zero] using
      (density_tendsto_zero 0 hδ).const_mul B
  have he0 : ∀ᶠ Y : ℝ in atTop, A0 * zeroth 0 δ Y < (1 / 4 : ℝ) :=
    h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have he3 : ∀ᶠ Y : ℝ in atTop, A3 * zeroth 3 δ Y < (1 / 4 : ℝ) :=
    h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have heB : ∀ᶠ Y : ℝ in atTop, B * exp (-δ * Y ^ 2) < (1 / 4 : ℝ) :=
    hB.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (he0.and (he3.and heB))
  let Y0 : ℝ := max floor (max 1 M)
  have hfloor : floor ≤ Y0 := le_max_left _ _
  have hone : 1 ≤ Y0 := (le_max_left 1 M).trans (le_max_right floor (max 1 M))
  have hMY : M ≤ Y0 := (le_max_right 1 M).trans (le_max_right floor (max 1 M))
  refine ⟨Y0, hfloor, hone, ?_⟩
  intro Y hY
  have h := hM Y (hMY.trans hY)
  exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩

end GiantVortex.SourceTailDataAssembly

end
