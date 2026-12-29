module

public import GiantVortex.RadialLinearOriginFlux
public import GiantVortex.RadialInnerScalarFluxBound
public import GiantVortex.RadialBoundedCouplingInner
public import GiantVortex.RadialMagneticMonotonicity

/-! The inner scalar derivative estimate with its normalized endpoint amplitude. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem inner_deriv_bound_of_minimum_le {n : ℕ} {β R B : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 2 ≤ n) (hβ : 0 < β) (hβB : β ≤ B)
    (hlarge : 4 * (B + 1) ≤ (n : ℝ) ^ 2)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0]
      (fun r : ℝ => r ^ 4)) :
    ∀ r ∈ Ioc (0 : ℝ) 1,
      |deriv U.1 r| ≤ ((n : ℝ) ^ 2 + B) * U.1 1 := by
  obtain ⟨hφ, hflux⟩ := RadialVariation.scalar_regularity_of_minimum hU hmin
  have hlinear := normalized_inner_bound_of_minimum_le hn hβ hβB hlarge hU hmin hR hE
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  have ha := (RadialMagnetic.magnetic_monotonicity_of_minimum (by omega) hU hmin).2.2.2
  have hA : 0 ≤ U.1 1 := (hU.2.2.2.1 1 (by norm_num)).1
  have hB : 0 ≤ B := hβ.le.trans hβB
  apply RadialOrigin.deriv_bound_of_linear_origin_and_bounded_flux_deriv hφ hA
    (mul_nonneg (add_nonneg (sq_nonneg (n : ℝ)) hB) hA)
  all_goals intro r hr
  simpa only [abs_of_nonneg (hU.2.2.2.1 r hr.1).1] using hlinear r hr
  rw [(hflux r hr.1).deriv]
  exact RadialOrigin.scalar_flux_abs_le_of_caps_and_linear_bound hβ.le hβB hr.1 hr.2
    (hU.2.2.2.1 r hr.1).2 (ha r hr.1) (hU.2.2.2.1 r hr.1).1 (hcap r hr.1) hA
    (hlinear r hr)

end GiantVortex.RadialCore
end
