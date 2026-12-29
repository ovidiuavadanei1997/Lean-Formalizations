module

public import GiantVortex.RadialScalarOriginBound
public import GiantVortex.RadialLinearOriginFlux
public import GiantVortex.RadialInnerScalarFluxBound
public import GiantVortex.RadialMagneticMonotonicity

/-! The zero scalar-flux trace for every actual minimizer of degree at least two. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem scalar_flux_tendsto_zero_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    Tendsto (fun r => r * deriv U.1 r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hφ, hflux⟩ := RadialVariation.scalar_regularity_of_minimum hU hmin
  obtain ⟨ρ, hρ, hnear⟩ := scalar_linear_bound_of_minimum hn hβ hU hmin
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  have hlinear : ∀ r ∈ Ioc (0 : ℝ) 1, |U.1 r| ≤ ρ⁻¹ * r := by
    intro r hr
    rw [abs_of_nonneg (hU.2.2.2.1 r hr.1).1]
    by_cases hsmall : r ≤ ρ
    · exact hnear r ⟨hr.1, hsmall⟩
    · exact (hcap r hr.1).trans (calc
        1 = ρ⁻¹ * ρ := (inv_mul_cancel₀ hρ.ne').symm
        _ ≤ ρ⁻¹ * r := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall)
          (inv_nonneg.mpr hρ.le))
  have ha := (RadialMagnetic.magnetic_monotonicity_of_minimum (by omega) hU hmin).2.2.2
  apply weighted_deriv_tendsto_zero_of_linear_origin hφ (inv_nonneg.mpr hρ.le)
    (mul_nonneg (add_nonneg (sq_nonneg (n : ℝ)) hβ.le) (inv_nonneg.mpr hρ.le)) hlinear
  intro r hr
  rw [(hflux r hr.1).deriv]
  exact scalar_flux_abs_le_of_caps_and_linear_bound hβ.le le_rfl hr.1 hr.2
    (hU.2.2.2.1 r hr.1).2 (ha r hr.1) (hU.2.2.2.1 r hr.1).1 (hcap r hr.1)
    (inv_nonneg.mpr hρ.le) ((le_abs_self _).trans (hlinear r hr))

end GiantVortex.RadialOrigin
end
