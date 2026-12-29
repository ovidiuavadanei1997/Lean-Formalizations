module

public import GiantVortex.RadialMagneticRadiusExistence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The lower magnetic parabola used in coarse localization and core barriers. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialMagnetic

theorem lower_parabola_of_minimum {n : ℕ} {β R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 0 < R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    ∀ x ∈ Ioi (0 : ℝ), max (1 - x ^ 2 / R ^ 2) 0 ≤ U.2 x := by
  have hg := (magnetic_monotonicity_of_minimum (by omega) hU hmin).1
  have hc := weighted_deriv_limit_of_radius hn hβ hU hmin hR hE
  have ha := (RadialVariation.magnetic_regularity_of_minimum (by omega) hU hmin).1
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, sub_self] using
      hU.2.2.2.2.2.1.sub ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hr.pow 2).div_const (R ^ 2)))
  intro x hx
  have hd : ∀ y ∈ Ioc 0 x, HasDerivAt (fun r => U.2 r - (1 - r ^ 2 / R ^ 2))
      (y * (y⁻¹ * deriv U.2 y + 2 / R ^ 2)) y := by
    intro y hy
    convert ((ha.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hy.1)).hasDerivAt.fun_sub
      ((hasDerivAt_const y (1 : ℝ)).fun_sub (((hasDerivAt_id' y).pow 2).div_const (R ^ 2))) using 1
    field_simp [hy.1.ne', hR.ne']
    ring
  have hlow := RadialOrigin.limit_le_of_deriv_nonneg hd
    (fun y hy => mul_nonneg hy.1.le (by
      have h := zero_limit_le_of_monotone hg hc hy.1
      rw [neg_div] at h
      linarith only [h])) hlim x ⟨hx, le_rfl⟩
  exact max_le (sub_nonneg.mp hlow) (hU.2.2.2.1 x hx).2

end GiantVortex.RadialMagnetic
end
