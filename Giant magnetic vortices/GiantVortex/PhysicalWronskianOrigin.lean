module

public import GiantVortex.RadialLangerWronskian
public import GiantVortex.RadialMinimizerUniformOriginJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical scalar Wronskian has zero one-sided trace at the vortex origin. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem langer_branch_wronskian_tendsto_zero_of_minimum
    {n : ℕ} {β R : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 6 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (a b : ℝ) :
    Tendsto (fun r =>
      deriv (fun s => Real.sqrt s * U.1 s) r * RadialFrobenius.branch n a b r -
        (Real.sqrt r * U.1 r) * deriv (RadialFrobenius.branch n a b) r)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hφ, _, _⟩ := RadialVariation.classical_equations_of_minimum (by omega) hU hmin
  have hD : ∀ r : ℝ, 0 < r → HasDerivAt U.1 (deriv U.1 r) r :=
    fun r hr => ((hφ.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hr)).hasDerivAt
  have hm : (1 : ℝ) ≤ (n / 3 : ℕ) :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (RadialOrigin.degree_origin_exponent_bounds hn).1
  have hvalue : ∀ r ∈ Ioc (0 : ℝ) 1, |U.1 r| ≤ U.1 1 * r :=
    fun r hr => (RadialOrigin.unit_origin_uniform_jets_of_minimum hn hβ hβ4 hU hmin
      hR hE r hr).1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_le_one hr.1.le hr.2 hm) (hU.2.2.2.1 1 zero_lt_one).1)
  have hjet : ∀ r ∈ Ioc (0 : ℝ) 1, |deriv U.1 r| ≤ 12 * (n : ℝ) * U.1 1 :=
    fun r hr => by
      simpa only [mul_one] using
        (RadialOrigin.unit_origin_uniform_jets_of_minimum hn hβ hβ4 hU hmin
          hR hE r hr).2.1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_one hr.1.le hr.2 (sub_nonneg.mpr hm))
            (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
              (hU.2.2.2.1 1 zero_lt_one).1))
  exact langer_branch_wronskian_tendsto_zero hD hvalue hjet hU.2.2.2.2.1
    n (by omega) a b

end GiantVortex.RadialCore
end
