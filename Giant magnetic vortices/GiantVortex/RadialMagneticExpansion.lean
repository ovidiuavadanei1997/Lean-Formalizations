module

public import GiantVortex.RadialScalarOriginBound
public import GiantVortex.RadialMagneticEndpoint
public import GiantVortex.RadialQuarticRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The full quartic magnetic expansion for actual radial minimizers. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialMagnetic

theorem source_linear_bound_of_scalar_linear_bound {a φ : ℝ → ℝ} {C x : ℝ}
    (hx : 0 < x) (hC : 0 ≤ C) (ha : 0 ≤ a x) (ha1 : a x ≤ 1)
    (hφ : 0 ≤ φ x) (hφ1 : φ x ≤ C * x) :
    0 ≤ 2 * a x * φ x ^ 2 / x ∧ 2 * a x * φ x ^ 2 / x ≤ 2 * C ^ 2 * x := by
  constructor
  · positivity
  · have hs : φ x ^ 2 ≤ (C * x) ^ 2 :=
      (sq_le_sq₀ hφ (mul_nonneg hC hx.le)).mpr hφ1
    have hp := mul_le_mul ha1 hs (sq_nonneg (φ x)) zero_le_one
    calc
      2 * a x * φ x ^ 2 / x = 2 * (a x * φ x ^ 2) / x := by ring
      _ ≤ 2 * (C * x) ^ 2 / x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hp)
          (by norm_num)) hx.le
      _ = 2 * C ^ 2 * x := by field_simp

theorem quartic_expansion_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ c : ℝ, c < 0 ∧
      Tendsto (fun r : ℝ => r⁻¹ * deriv U.2 r) (𝓝[>] 0) (𝓝 c) ∧
      (fun r => U.2 r - (1 + c / 2 * r ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) := by
  obtain ⟨c, hc, hlim⟩ := exists_negative_weighted_deriv_limit_of_minimum (by omega) hU hmin
  obtain ⟨ρ, hρ, hφ⟩ := RadialOrigin.scalar_linear_bound_of_minimum hn hβ hU hmin
  obtain ⟨haC, hdg⟩ := RadialVariation.magnetic_regularity_of_minimum (by omega) hU hmin
  have ha1 := (magnetic_monotonicity_of_minimum (by omega) hU hmin).2.2.2
  have hsource : ∀ x ∈ Ioc 0 ρ,
      0 ≤ 2 * U.2 x * U.1 x ^ 2 / x ∧
      2 * U.2 x * U.1 x ^ 2 / x ≤ 2 * (ρ⁻¹) ^ 2 * x :=
    fun x hx => source_linear_bound_of_scalar_linear_bound hx.1 (inv_nonneg.mpr hρ.le)
      (hU.2.2.2.1 x hx.1).2 (ha1 x hx.1) (hU.2.2.2.1 x hx.1).1 (hφ x hx)
  have hg := RadialOrigin.quadratic_flux_bound (fun x hx => hdg x hx.1) hsource hlim
  have hda : ∀ x ∈ Ioc 0 ρ,
      HasDerivAt U.2 (x * (x⁻¹ * deriv U.2 x)) x := by
    intro x hx
    convert ((haC.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hx.1)).hasDerivAt using 1
    field_simp [hx.1.ne']
  have hrem := RadialOrigin.quartic_primitive_bound hda hg hU.2.2.2.2.2.1
  refine ⟨c, hc, hlim, isBigO_iff.mpr ⟨(ρ⁻¹) ^ 2 / 4, ?_⟩⟩
  filter_upwards [Ioc_mem_nhdsGT hρ] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hrem x hx).1,
    abs_of_nonneg (pow_nonneg hx.1.le 4)] using (hrem x hx).2

end GiantVortex.RadialMagnetic
end
