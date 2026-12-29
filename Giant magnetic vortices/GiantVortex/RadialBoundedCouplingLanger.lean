module

public import GiantVortex.RadialLangerCalculus
public import GiantVortex.RadialBoundedCouplingPotential
public import GiantVortex.RadialMagneticLowerParabola
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual-minimizer Langer equation and its coercive core potential. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem langer_curvature_of_minimum_le {n : ℕ} {β C R x B : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β) (hβB : β ≤ B)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hC : 0 < C) (hR : 2 ≤ R) (hscale : R ^ 2 ≤ C * (n : ℝ))
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (hx : 0 < x) (hfar : C * (B + 4) ≤ R - x) :
    ((R - x) / C) ^ 2 / 4 * (Real.sqrt x * U.1 x) ≤
      deriv (deriv (fun r => Real.sqrt r * U.1 r)) x := by
  obtain ⟨hφ, _, hEq⟩ := RadialVariation.classical_equations_of_minimum (by omega) hU hmin
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hB : 0 ≤ B := hβ.le.trans hβB
  have hcut : 0 < C * (B + 4) := mul_pos hC (by linarith only [hB])
  have hxR : x ≤ R := by linarith only [hfar, hcut]
  have ha := (le_max_left (1 - x ^ 2 / R ^ 2) 0).trans
    (RadialMagnetic.lower_parabola_of_minimum hn hβ hU hmin hR0 hE x hx)
  have hp := core_langer_potential_lower_le (by exact_mod_cast hn) hC hR hx hxR hscale hfar ha hβ.le hβB
    (φ := U.1 x)
  have he : deriv (deriv U.1) x + x⁻¹ * deriv U.1 x =
      ((n : ℝ) ^ 2 / x ^ 2 * U.2 x ^ 2 + β * (U.1 x ^ 2 - 1)) * U.1 x := by
    convert (hEq x hx).1 using 1; ring
  rw [langer_equation (P := fun r => (n : ℝ) ^ 2 / r ^ 2 * U.2 r ^ 2 + β * (U.1 r ^ 2 - 1)) hφ hx he]
  convert mul_le_mul_of_nonneg_right hp
    (mul_nonneg (Real.sqrt_nonneg x) (hU.2.2.2.1 x hx).1) using 1; ring

end GiantVortex.RadialCore
end
