module

public import GiantVortex.PositiveKernelPowerBound
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The singular integrating-factor boundary term vanishes from the scaled endpoint limits. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.PositiveScalarIntegratingFactor

theorem kernel_div_radius_tendsto_zero {π : ℝ → ℝ} (hπ : ContinuousOn π (Ioi 0))
    {L ν : ℝ} (hL : 0 < L) (hν : 1 / 2 < ν)
    (hscale : Tendsto (fun u : ℝ => u * π u) (𝓝[>] 0) (𝓝 ν)) :
    Tendsto (fun u : ℝ => kernel π L u / u) (𝓝[>] 0) (𝓝 0) := by
  let p := ν + 1 / 2
  have hp : 1 < p := by dsimp only [p]; linarith only [hν]
  have he : ∀ᶠ u in 𝓝[>] (0 : ℝ), p ≤ 2 * u * π u := by
    have hlim := hscale.const_mul 2
    have hlt : p < 2 * ν := by dsimp only [p]; linarith only [hν]
    filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with u hu
    simpa only [mul_assoc] using hu.le
  obtain ⟨U, hU, hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  let C := kernel π L U * U ^ (-p)
  have hpower := kernel_power_bound hπ hL hU hbound
  have hlim : Tendsto (fun u : ℝ => C * u ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hext : 0 < p - 1 := sub_pos.mpr hp
    simpa only [Real.zero_rpow hext.ne', mul_zero] using
      (((Real.continuous_rpow_const hext.le).tendsto 0).const_mul C).mono_left nhdsWithin_le_nhds
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (div_pos (kernel_pos π L u) hu).le
  · filter_upwards [Ioc_mem_nhdsGT hU] with u hu
    rw [Real.rpow_sub hu.1, Real.rpow_one, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hpower u hu) hu.1.le

theorem kernel_mul_tendsto_zero {π f : ℝ → ℝ} (hπ : ContinuousOn π (Ioi 0))
    {L ν c : ℝ} (hL : 0 < L) (hν : 1 / 2 < ν)
    (hscale : Tendsto (fun u : ℝ => u * π u) (𝓝[>] 0) (𝓝 ν))
    (hf : Tendsto (fun u : ℝ => u * f u) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun u : ℝ => kernel π L u * f u) (𝓝[>] 0) (𝓝 0) := by
  have ht := (kernel_div_radius_tendsto_zero hπ hL hν hscale).mul hf
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  field_simp [hu.ne']

end GiantVortex.PositiveScalarIntegratingFactor
end
