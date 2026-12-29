module

public import GiantVortex.PhysicalMagneticTailBounds
public import GiantVortex.ScalarTailForcingBound
public import GiantVortex.EmptyCorePotentialAlgebra
import Mathlib.Tactic.Ring

/-! The actual nonlinear Langer forcing is uniformly bounded throughout the full physical tail. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem physical_scalar_forcing_abs_le
    {n : ℕ} {β R t δ u : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 6 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R) (hscale : (n : ℝ) ≤ 2 * R ^ 2)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (ht : 1 ≤ t) (htR : t < R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hsmall : ∀ r ∈ Ioc 0 t, |U.1 r| ≤ δ) (hu : u ∈ Ioc 0 t) :
    let γ₀ := (n : ℝ) / u - n * u / R ^ 2
    let H := (n : ℝ) / u * U.2 u - γ₀
    |(2 * γ₀ * H + H ^ 2 + β * U.1 u ^ 2) * (Real.sqrt u * U.1 u)| ≤
      16 * R ^ 9 * δ ^ 2 := by
  intro γ₀ H
  have huR : u < R := hu.2.trans_lt htR
  have hγ0 : 0 ≤ γ₀ :=
    (mul_nonneg (div_nonneg (Nat.cast_nonneg n) (sq_nonneg R))
      (sub_nonneg.mpr huR.le)).trans
        (EmptyCore.gauge_ge_slope_distance hu.1 huR (Nat.cast_nonneg n))
  have hγ : |γ₀| ≤ (n : ℝ) / u := by
    simpa only [abs_of_nonneg hγ0] using sub_le_self ((n : ℝ) / u)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hu.1.le) (sq_nonneg R))
  have hη : R - (R - u) ∈ Ioc 0 t := by simpa only [sub_sub_cancel] using hu
  have hH : |H| ≤ (n : ℝ) * u ^ 2 * δ ^ 2 := by
    simpa only [sub_sub_cancel] using
      (magnetic_discrepancy_bounds_of_scalar_tail hn hβ hβ4 hU hmin hR hE ht hδ hsmall hη).1
  exact scalar_tail_forcing_abs_le (Nat.cast_nonneg n) hscale
    ((by norm_num : (1 : ℝ) ≤ 2).trans hR) hu.1 huR.le hδ hδ1 hγ hH (hsmall u hu)
    (by simpa only [abs_of_pos hβ] using hβ4)

end GiantVortex.RadialCore
end
