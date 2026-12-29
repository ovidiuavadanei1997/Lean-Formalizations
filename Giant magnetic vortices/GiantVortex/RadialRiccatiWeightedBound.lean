module

public import GiantVortex.PositiveKernelEndpoint
public import GiantVortex.PositiveEndpointComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integrating-factor estimate after combining the source's two finite integral identities. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialRiccati
open PositiveScalarIntegratingFactor

theorem weighted_error_hasDerivAt {π ρ : ℝ → ℝ} {πp L u A : ℝ}
    (hπ : ContinuousOn π (Ioi 0)) (hL : 0 < L) (hu : 0 < u)
    (hdπ : HasDerivAt π πp u)
    (hdρ : HasDerivAt ρ (-2 * π u * ρ u - ρ u ^ 2 - πp) u) :
    HasDerivAt (fun t => kernel π L t * (ρ t - A * π t))
      (kernel π L u * (-(ρ u ^ 2) - (1 + A) * πp - 2 * A * π u ^ 2)) u := by
  have hd := (kernel_hasDerivAt hπ hL hu).mul (hdρ.sub (hdπ.const_mul A))
  simp only [Pi.mul_def, Pi.sub_def] at hd
  convert hd using 1
  ring

theorem error_upper_bound {π πp ρ : ℝ → ℝ} {L ν c δ : ℝ}
    (hπ : ContinuousOn π (Ioi 0)) (hL : 0 < L) (hν : 1 / 2 < ν)
    (hδ0 : 0 ≤ δ) (hδ2 : δ < 2)
    (hdπ : ∀ u ∈ Ioc 0 L, HasDerivAt π (πp u) u)
    (hdρ : ∀ u ∈ Ioc 0 L, HasDerivAt ρ (-2 * π u * ρ u - ρ u ^ 2 - πp u) u)
    (hratio : ∀ u ∈ Ioc 0 L, -πp u ≤ δ * π u ^ 2)
    (hscaleπ : Tendsto (fun u : ℝ => u * π u) (𝓝[>] 0) (𝓝 ν))
    (hscaleρ : Tendsto (fun u : ℝ => u * ρ u) (𝓝[>] 0) (𝓝 c)) :
    ρ L ≤ (δ / (2 - δ)) * π L := by
  let A := δ / (2 - δ)
  have hden : 0 < 2 - δ := sub_pos.mpr hδ2
  have hA : 0 ≤ A := div_nonneg hδ0 hden.le
  have hbalance : (1 + A) * δ = 2 * A := by
    dsimp only [A]
    field_simp [hden.ne']
    ring
  have hd := fun u (hu : u ∈ Ioc 0 L) =>
    weighted_error_hasDerivAt (A := A) hπ hL hu.1 (hdπ u hu) (hdρ u hu)
  have hsign : ∀ u ∈ Ioc 0 L,
      kernel π L u * (-(ρ u ^ 2) - (1 + A) * πp u - 2 * A * π u ^ 2) ≤ 0 := by
    intro u hu
    apply mul_nonpos_of_nonneg_of_nonpos (kernel_pos π L u).le
    have hb := mul_le_mul_of_nonneg_left (hratio u hu) (by linarith only [hA] : 0 ≤ 1 + A)
    rw [← mul_assoc, hbalance] at hb
    nlinarith only [hb, sq_nonneg (ρ u)]
  have hlim : Tendsto (fun u : ℝ => kernel π L u * (ρ u - A * π u)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (kernel_mul_tendsto_zero hπ hL hν hscaleπ hscaleρ).sub
      ((kernel_mul_tendsto_zero hπ hL hν hscaleπ hscaleπ).const_mul A)
    simp only [mul_zero, sub_zero] at ht
    convert ht using 1
    funext u
    ring
  have h := RadialOrigin.le_limit_of_deriv_nonpos hd hsign hlim L ⟨hL, le_rfl⟩
  rw [kernel_self, one_mul] at h
  exact sub_nonpos.mp h

end GiantVortex.RadialRiccati
end
