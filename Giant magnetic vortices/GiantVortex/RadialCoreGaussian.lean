module

public import GiantVortex.RadialMinimizerLanger
public import GiantVortex.RadialLangerGaussianComparison
public import GiantVortex.RadialScalarCapBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Whole-core Gaussian control of the actual Langer profile. Constants use
only the coarse radius coefficient, never an individual minimizer's origin data. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem langer_gaussian_of_minimum {n : ℕ} {β C R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hC : 0 < C) (hR : 2 ≤ R) (hscale : R ^ 2 ≤ C * (n : ℝ))
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    ∀ x : ℝ, 0 < x → 4 * C ≤ R - x →
      Real.sqrt x * U.1 x ≤
        (Real.sqrt R * Real.exp ((1 / (4 * C)) * (4 * C) ^ 2)) *
          Real.exp (-(1 / (4 * C)) * (R - x) ^ 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  let κ : ℝ := 1 / (4 * C)
  have hκ : 0 < κ := one_div_pos.mpr (mul_pos (by norm_num) hC)
  have hφ := (RadialVariation.scalar_regularity_of_minimum hU hmin).1
  have hΨ : ContDiffOn ℝ 2 (fun r => Real.sqrt r * U.1 r) (Ioi 0) :=
    (contDiffOn_id.sqrt (fun r hr => ne_of_gt hr)).mul hφ
  have hΨ0 : Tendsto (fun r => Real.sqrt r * U.1 r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).mul hU.2.2.2.2.1
  intro x hx hfar
  have hb : 0 < R - 4 * C := by linarith only [hx, hfar]
  have hboundary : Real.sqrt (R - 4 * C) * U.1 (R - 4 * C) ≤ Real.sqrt R :=
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (RadialCap.scalar_le_one_of_minimum hβ hU hmin _ hb)).trans
      (Real.sqrt_le_sqrt (by linarith only [hC]))
  have hcancel : (Real.sqrt R * Real.exp (κ * (4 * C) ^ 2)) *
      Real.exp (-κ * (R - (R - 4 * C)) ^ 2) = Real.sqrt R := by
    rw [show R - (R - 4 * C) = 4 * C by ring, mul_assoc, ← Real.exp_add,
      show κ * (4 * C) ^ 2 + -κ * (4 * C) ^ 2 = 0 by ring, Real.exp_zero, mul_one]
  have hcurv : ∀ y ∈ Ioc 0 (R - 4 * C),
      4 * κ ^ 2 * (R - y) ^ 2 * (Real.sqrt y * U.1 y) ≤
        deriv (deriv (fun r => Real.sqrt r * U.1 r)) y := by
    intro y hy
    convert langer_curvature_of_minimum hn hβ hβ4 hU hmin hC hR hscale hE hy.1
      (by linarith only [hy.2]) using 1
    dsimp [κ]
    field_simp
  exact gaussian_comparison_at_zero hΨ
    (mul_pos (Real.sqrt_pos.mpr hR0) (Real.exp_pos _)) hκ hΨ0
    (by rw [hcancel]; exact hboundary) hcurv x ⟨hx, by linarith only [hfar]⟩

theorem scalar_weighted_gaussian_of_minimum {n : ℕ} {β C R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hC : 0 < C) (hR : 2 ≤ R) (hscale : R ^ 2 ≤ C * (n : ℝ))
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    {x : ℝ} (hx : 0 < x) (hfar : 4 * C ≤ R - x) :
    x * U.1 x ^ 2 ≤
      Real.exp (2 * (1 / (4 * C)) * (4 * C) ^ 2) * R *
        Real.exp (-(2 * (1 / (4 * C))) * (R - x) ^ 2) := by
  have h := langer_gaussian_of_minimum hn hβ hβ4 hU hmin hC hR hscale hE x hx hfar
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 2).trans hR
  have hsquare := pow_le_pow_left₀
    (mul_nonneg (Real.sqrt_nonneg x) (hU.2.2.2.1 x hx).1) h 2
  simpa only [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hR0, ← Real.exp_nat_mul,
    Nat.cast_ofNat, mul_assoc, mul_neg, neg_mul, mul_comm, mul_left_comm] using hsquare

end GiantVortex.RadialCore
end
