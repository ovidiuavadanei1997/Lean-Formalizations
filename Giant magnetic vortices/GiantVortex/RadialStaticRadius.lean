module

public import GiantVortex.RadialMagneticRadiusExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Magnetic radius for all positive degrees. The scalar expansion implies
the linear estimate even in the borderline case of degree one. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialStatic
open RadialMagnetic

private theorem linear_bound {n : ℕ} {φ : ℝ → ℝ} {c : ℝ} (hn : 1 ≤ n) (hc : 0 < c)
    (hφ : (fun r => φ r - c * r ^ n) =O[𝓝[>] 0] (fun r : ℝ => r ^ (n + 2))) :
    ∃ B ρ : ℝ, 0 ≤ B ∧ 0 < ρ ∧ ∀ x ∈ Ioc 0 ρ, φ x ≤ B * x := by
  obtain ⟨C, hC, hb⟩ := hφ.exists_pos
  obtain ⟨r, hr, hnear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hb.bound
  refine ⟨C + c, min r 1, (add_pos hC hc).le, lt_min hr zero_lt_one, ?_⟩
  intro x hx
  have hx1 := hx.2.trans (min_le_right r 1)
  have he := hnear ⟨hx.1, hx.2.trans (min_le_left r 1)⟩
  change ‖φ x - c * x ^ n‖ ≤ C * ‖x ^ (n + 2)‖ at he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1.le _)] at he
  have hpow (m : ℕ) (hm : 1 ≤ m) : x ^ m ≤ x := by
    simpa only [pow_one] using pow_le_pow_of_le_one hx.1.le hx1 hm
  have h := (le_abs_self _).trans (he.trans
    (mul_le_mul_of_nonneg_left (hpow (n+2) (by omega)) hC.le))
  rw [add_mul]
  exact (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hpow n hn) hc.le))

/-- The positive radius is uniquely determined by the quartic remainder.
This lemma uses no eventual degree threshold. -/
theorem magnetic_expansion {n : ℕ} {β c : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hc : 0 < c)
    (hφ : (fun r => U.1 r - c * r ^ n) =O[𝓝[>] 0] (fun r : ℝ => r ^ (n + 2))) :
    ∃! R : ℝ, 0 < R ∧
      (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) := by
  obtain ⟨b, hb, hlim⟩ := exists_negative_weighted_deriv_limit_of_minimum hn hU hmin
  obtain ⟨B, ρ, hB, hρ, hlin⟩ := linear_bound hn hc hφ
  obtain ⟨haC, hdg⟩ := RadialVariation.magnetic_regularity_of_minimum hn hU hmin
  have ha1 := (magnetic_monotonicity_of_minimum hn hU hmin).2.2.2
  have hsource : ∀ x ∈ Ioc 0 ρ,
      0 ≤ 2 * U.2 x * U.1 x ^ 2 / x ∧
      2 * U.2 x * U.1 x ^ 2 / x ≤ 2 * B ^ 2 * x :=
    fun x hx => source_linear_bound_of_scalar_linear_bound hx.1 hB
      (hU.2.2.2.1 x hx.1).2 (ha1 x hx.1) (hU.2.2.2.1 x hx.1).1 (hlin x hx)
  have hg := RadialOrigin.quadratic_flux_bound (fun x hx => hdg x hx.1) hsource hlim
  have hda : ∀ x ∈ Ioc 0 ρ,
      HasDerivAt U.2 (x * (x⁻¹ * deriv U.2 x)) x := by
    intro x hx
    convert ((haC.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hx.1)).hasDerivAt using 1
    field_simp [hx.1.ne']
  have hrem := RadialOrigin.quartic_primitive_bound hda hg hU.2.2.2.2.2.1
  have hE : (fun r => U.2 r - (1 + b / 2 * r ^ 2)) =O[𝓝[>] 0]
      (fun r : ℝ => r ^ 4) := by
    refine isBigO_iff.mpr ⟨B ^ 2 / 4, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hρ] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hrem x hx).1,
      abs_of_nonneg (pow_nonneg hx.1.le 4)] using (hrem x hx).2
  obtain ⟨R, hR, _, hER⟩ := exists_positive_radius_of_negative_coefficient hb hE
  exact ⟨R, ⟨hR, hER⟩, fun _ hs => positive_radius_unique hs.1 hR hs.2 hER⟩

end GiantVortex.RadialStatic
end
