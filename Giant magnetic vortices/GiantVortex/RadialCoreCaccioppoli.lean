module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
import GiantVortex.RadialMinimizerZeroFlux
import GiantVortex.RadialOriginRealization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar tested equation with its actual zero-origin boundary term. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialCore

theorem scalar_weighted_square_integrable {n : ℕ} {β r : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : RadialAdmissible n β U) :
    IntegrableOn (fun u => u * U.1 u ^ 2) (Ioc 0 r) := by
  have hpos : ContinuousOn (fun u => u * U.1 u ^ 2) (Ioi 0) :=
    continuousOn_id.mul (hU.1.pow 2)
  have hlim : Tendsto (fun u => u * U.1 u ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have ht := (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul
      (hU.2.2.2.2.1.pow 2)
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using ht
  have hclosed := RadialOriginNormalization.continuousOn_closed_ray_of_trace hpos hlim
    (show (0 : ℝ) * U.1 0 ^ 2 = 0 by simp only [zero_mul])
  exact ((hclosed.mono (fun _ hx => hx.1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem core_coupling_integral_le_of_minimum {n : ℕ} {β r : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hr : 0 < r) :
    (∫ u in Ioc (0 : ℝ) r, (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2) ≤
      r * U.1 r * deriv U.1 r + β * ∫ u in Ioc (0 : ℝ) r, u * U.1 u ^ 2 := by
  obtain ⟨hφ, hflux⟩ := RadialVariation.scalar_regularity_of_minimum hU hmin
  let F : ℝ → ℝ := fun u => U.1 u * (u * deriv U.1 u)
  let d : ℝ → ℝ := fun u => u * deriv U.1 u ^ 2 +
    (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 + β * u * U.1 u ^ 2 * (U.1 u ^ 2 - 1)
  let g : ℝ → ℝ := fun u => (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 - β * (u * U.1 u ^ 2)
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (d u) u := by
    intro u hu
    have hdu := ((hφ.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hu)).hasDerivAt
    convert hdu.mul (hflux u hu) using 1
    dsimp only [d]
    ring
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hU.2.2.2.2.1.mul
      (RadialOrigin.scalar_flux_tendsto_zero_of_minimum hn hβ hU hmin)
  have hFC := RadialOriginNormalization.continuousOn_closed_ray_of_trace
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) hF0
    (show F 0 = 0 by dsimp only [F]; simp only [zero_mul, mul_zero])
  have hc : IntegrableOn (fun u => (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2) (Ioc 0 r) :=
    hU.2.2.2.2.2.2.2.2.2.2.1.mono_set (fun _ hu => hu.1)
  have hs := scalar_weighted_square_integrable (r := r) hU
  have hg : IntegrableOn g (Icc 0 r) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (f := g)).mpr (hc.sub (hs.const_mul β))
  have hle : ∀ u ∈ Ioo (0 : ℝ) r, g u ≤ d u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1.le
    have hh : 0 ≤ β * u * U.1 u ^ 2 * U.1 u ^ 2 := by positivity
    have hgrad : 0 ≤ u * deriv U.1 u ^ 2 := by positivity
    dsimp only [g, d]
    nlinarith only [hh, hgrad]
  have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hr.le
    (hFC.mono (fun _ hu => hu.1))
    (fun u hu => (hd u hu.1).hasDerivWithinAt) hg hle
  rw [intervalIntegral.integral_of_le hr.le] at hi
  change (∫ u in Ioc (0 : ℝ) r,
    (n : ℝ) ^ 2 / u * U.2 u ^ 2 * U.1 u ^ 2 - β * (u * U.1 u ^ 2)) ≤ F r - F 0 at hi
  rw [integral_sub hc (hs.const_mul β), integral_const_mul] at hi
  dsimp only [F] at hi
  simp only [zero_mul, mul_zero, sub_zero] at hi
  nlinarith only [hi]

end GiantVortex.RadialCore
end
