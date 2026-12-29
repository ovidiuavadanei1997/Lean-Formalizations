module

public import GiantVortex.RadialVolterraIntegrability
public import GiantVortex.RadialVolterraCalculus
public import GiantVortex.RadialMagneticRadiusExistence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The manuscript's exact magnetic Volterra formulas, using one-sided origin
limits and the genuine radial equation; no differentiation of a Big-O bound. -/

public section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem magnetic_remainder_derivative_volterra_of_minimum {n : ℕ} {β R u : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 0 < R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (hu : 0 < u) :
    deriv U.2 u + 2 * u / R ^ 2 =
      2 * u * ∫ r in (0 : ℝ)..u, U.2 r * U.1 r ^ 2 / r := by
  have hi := magnetic_source_intervalIntegrable (by omega : 1 ≤ n) hU hu
  have hg := (RadialVariation.magnetic_regularity_of_minimum (by omega : 1 ≤ n) hU hmin).2
  have hlim := RadialMagnetic.weighted_deriv_limit_of_radius hn hβ hU hmin hR hE
  have hi2 : IntervalIntegrable (fun r => 2 * U.2 r * U.1 r ^ 2 / r) volume 0 u := by
    convert hi.const_mul 2 using 1; ext r; ring
  have hFTC := RadialOrigin.integral_zero_to_of_hasDerivAt hu
    (fun x hx => hg x hx.1) hi2 hlim
  have hInt : (∫ r in (0 : ℝ)..u, 2 * U.2 r * U.1 r ^ 2 / r) =
      2 * ∫ r in (0 : ℝ)..u, U.2 r * U.1 r ^ 2 / r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  rw [hInt] at hFTC
  field_simp [hu.ne', hR.ne'] at hFTC ⊢
  nlinarith only [hFTC]

theorem magnetic_remainder_volterra_of_minimum {n : ℕ} {β R u : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 0 < R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (hu : 0 < u) :
    U.2 u - (1 - u ^ 2 / R ^ 2) =
      ∫ r in (0 : ℝ)..u, (u ^ 2 - r ^ 2) / r * U.2 r * U.1 r ^ 2 := by
  obtain ⟨ha, hg⟩ := RadialVariation.magnetic_regularity_of_minimum (by omega : 1 ≤ n) hU hmin
  let F : ℝ → ℝ := fun r => (u ^ 2 - r ^ 2) / 2 * (r⁻¹ * deriv U.2 r + 2 / R ^ 2) +
    U.2 r - (1 - r ^ 2 / R ^ 2)
  have hd : ∀ x ∈ Ioc 0 u, HasDerivAt F ((u ^ 2 - x ^ 2) / x * U.2 x * U.1 x ^ 2) x := by
    intro x hx
    convert magnetic_volterra_antiderivative (R := R) (u := u) hx.1
      ((ha.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hx.1)).hasDerivAt
      (hg x hx.1) using 1
    ring
  have hi : IntervalIntegrable (fun r => (u ^ 2 - r ^ 2) / r * U.2 r * U.1 r ^ 2) volume 0 u := by
    convert (magnetic_source_intervalIntegrable (by omega : 1 ≤ n) hU hu).continuousOn_mul
      ((continuousOn_const (c := u ^ 2)).sub (continuousOn_id.pow 2)) using 1
    ext r
    simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    ring
  have hlim := RadialMagnetic.weighted_deriv_limit_of_radius hn hβ hU hmin hR hE
  have hgz : Tendsto (fun r => r⁻¹ * deriv U.2 r + 2 / R ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r => r⁻¹ * deriv U.2 r + 2 / R ^ 2)
        (𝓝[>] 0) (𝓝 (-2 / R ^ 2 + 2 / R ^ 2)) :=
      hlim.add (tendsto_const_nhds (x := 2 / R ^ 2))
    simpa only [show -2 / R ^ 2 + 2 / R ^ 2 = 0 by ring] using ht
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa only [F, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero, zero_add, zero_div, sub_self] using
      (((((tendsto_const_nhds (x := u ^ 2)).sub (hr.pow 2)).div_const 2).mul hgz).add
        hU.2.2.2.2.2.1).sub ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hr.pow 2).div_const (R ^ 2)))
  have hFTC := RadialOrigin.integral_zero_to_of_hasDerivAt hu hd hi hF0
  simpa only [F, sub_self, zero_div, zero_mul, zero_add, sub_zero] using hFTC.symm

end GiantVortex.RadialCore
end
