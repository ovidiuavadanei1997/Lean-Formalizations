module

public import GiantVortex.PhysicalMagneticTailSource
public import GiantVortex.RadialExactVolterra
import Mathlib.Tactic.Ring

/-! Quantitative Volterra estimates retain the radial factors needed at the singular origin. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem magnetic_volterra_abs_bounds_of_scalar_tail
    {n : ℕ} {β R t δ u : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 6 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (ht : 1 ≤ t) (hδ : 0 ≤ δ)
    (hsmall : ∀ r ∈ Ioc 0 t, |U.1 r| ≤ δ) (hu : u ∈ Ioc 0 t) :
    |U.2 u - (1 - u ^ 2 / R ^ 2)| ≤ u ^ 3 * δ ^ 2 ∧
      |deriv U.2 u + 2 * u / R ^ 2| ≤ 2 * u ^ 2 * δ ^ 2 := by
  have hF := magnetic_source_le_of_scalar_tail hn hβ hβ4 hU hmin hR hE ht hδ hsmall
  have hFI : ∀ r ∈ Ioc 0 u, ‖U.2 r * U.1 r ^ 2 / r‖ ≤ δ ^ 2 :=
    fun r hr => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hF r ⟨hr.1, hr.2.trans hu.2⟩).1] using
        (hF r ⟨hr.1, hr.2.trans hu.2⟩).2
  have hInt : |∫ r in (0 : ℝ)..u, U.2 r * U.1 r ^ 2 / r| ≤ δ ^ 2 * u := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hu.1] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u) (fun r hr =>
        hFI r (by simpa only [uIoc_of_le hu.1.le] using hr))
  have hkernel : ∀ r ∈ Ioc 0 u,
      ‖(u ^ 2 - r ^ 2) / r * U.2 r * U.1 r ^ 2‖ ≤ u ^ 2 * δ ^ 2 := by
    intro r hr
    have hc : 0 ≤ u ^ 2 - r ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hr.1.le hr.2 2)
    rw [show (u ^ 2 - r ^ 2) / r * U.2 r * U.1 r ^ 2 =
      (u ^ 2 - r ^ 2) * (U.2 r * U.1 r ^ 2 / r) by ring,
      norm_mul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul (sub_le_self _ (sq_nonneg r)) (hFI r hr) (norm_nonneg _) (sq_nonneg u)
  have hQ : |∫ r in (0 : ℝ)..u, (u ^ 2 - r ^ 2) / r * U.2 r * U.1 r ^ 2| ≤
      u ^ 2 * δ ^ 2 * u := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hu.1] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u) (fun r hr =>
        hkernel r (by simpa only [uIoc_of_le hu.1.le] using hr))
  rw [magnetic_remainder_volterra_of_minimum (by omega) hβ hU hmin
    (lt_of_lt_of_le (by norm_num) hR) hE hu.1,
    magnetic_remainder_derivative_volterra_of_minimum (by omega) hβ hU hmin
      (lt_of_lt_of_le (by norm_num) hR) hE hu.1]
  refine ⟨hQ.trans_eq (by ring), ?_⟩
  rw [abs_mul, abs_of_pos (mul_pos (by norm_num) hu.1)]
  exact (mul_le_mul_of_nonneg_left hInt (mul_nonneg (by norm_num) hu.1.le)).trans_eq (by ring)

end GiantVortex.RadialCore
end
