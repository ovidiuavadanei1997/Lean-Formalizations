module

public import GiantVortex.RadialMinimizerUnitOriginJets
import Mathlib.Tactic.Linarith

/-! The scalar tail and normalized unit-core power bound control the magnetic Volterra source. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem magnetic_source_le_of_scalar_tail
    {n : ℕ} {β R t δ : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 6 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (ht : 1 ≤ t) (hδ : 0 ≤ δ)
    (hsmall : ∀ r ∈ Ioc 0 t, |U.1 r| ≤ δ) :
    ∀ r ∈ Ioc 0 t, 0 ≤ U.2 r * U.1 r ^ 2 / r ∧
      U.2 r * U.1 r ^ 2 / r ≤ δ ^ 2 := by
  intro r hr
  refine ⟨div_nonneg (mul_nonneg (hU.2.2.2.1 r hr.1).2 (sq_nonneg _)) hr.1.le, ?_⟩
  apply (div_le_iff₀ hr.1).mpr
  have ha : U.2 r * U.1 r ^ 2 ≤ U.1 r ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      ((RadialMagnetic.magnetic_monotonicity_of_minimum (by omega) hU hmin).2.2.2 r hr.1)
      (sq_nonneg (U.1 r))
  by_cases hr1 : r ≤ 1
  · have hφ1 : U.1 1 ≤ δ := (le_abs_self _).trans (hsmall 1 ⟨zero_lt_one, ht⟩)
    have hm : (1 : ℝ) ≤ (n / 3 : ℕ) :=
      (by norm_num : (1 : ℝ) ≤ 2).trans (RadialOrigin.degree_origin_exponent_bounds hn).1
    have hlinear : |U.1 r| ≤ δ * r :=
      ((RadialOrigin.unit_origin_power_jets_of_minimum hn hβ hβ4 hU hmin hR hE
        r ⟨hr.1, hr1⟩).1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_self_of_le_one hr.1.le hr1 hm) (hU.2.2.2.1 1 zero_lt_one).1)).trans
            (mul_le_mul_of_nonneg_right hφ1 hr.1.le)
    have hsquare : U.1 r ^ 2 ≤ δ ^ 2 * r ^ 2 := by
      simpa only [sq_abs, mul_pow] using
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hδ hr.1.le)).mpr hlinear
    exact (ha.trans hsquare).trans
      (mul_le_mul_of_nonneg_left (sq_le hr.1.le hr1) (sq_nonneg δ))
  · have hsquare : U.1 r ^ 2 ≤ δ ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hδ).mpr (hsmall r hr)
    exact (ha.trans hsquare).trans
      (le_mul_of_one_le_right (sq_nonneg δ) (le_of_not_ge hr1))

end GiantVortex.RadialCore
end
