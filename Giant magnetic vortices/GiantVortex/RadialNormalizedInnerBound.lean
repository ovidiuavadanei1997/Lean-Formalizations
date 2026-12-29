module

public import GiantVortex.NormalizedRadialLinearBarrier
public import GiantVortex.RadialMagneticLowerParabola
public import GiantVortex.RadialScalarCapBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The endpoint-normalized inner bound needed for the deep-core Volterra integral. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem inner_scalar_coefficient_ge_one {N R u a β φ : ℝ}
    (hN : 5 ≤ N) (hR : 2 ≤ R) (hu : 0 < u) (hu1 : u ≤ 1)
    (ha : 1 - u ^ 2 / R ^ 2 ≤ a) (hβ : 0 ≤ β) (hβ4 : β ≤ 4) :
    1 ≤ N ^ 2 * a ^ 2 + β * u ^ 2 * (φ ^ 2 - 1) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR0
  have huSq : u ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hu.le zero_le_one).mpr hu1
  have hRlarge : 4 ≤ R ^ 2 := by nlinarith only [hR, sq_nonneg (R - 2)]
  have hfrac : u ^ 2 / R ^ 2 ≤ 1 / 2 := (div_le_iff₀ hR2).mpr (by nlinarith only [huSq, hRlarge])
  have haHalf : 1 / 2 ≤ a := by linarith only [ha, hfrac]
  have ha0 : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans haHalf
  have hNa : 5 / 2 ≤ N * a := by
    have h := mul_le_mul hN haHalf (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith only [hN] : 0 ≤ N)
    linarith only [h]
  have hNasq : 25 / 4 ≤ N ^ 2 * a ^ 2 := by
    have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 5 / 2)
      ((by norm_num : (0 : ℝ) ≤ 5 / 2).trans hNa)).mpr hNa
    rw [mul_pow] at h
    norm_num at h ⊢
    exact h
  have hBetau : β * u ^ 2 ≤ 4 := by
    have h := mul_le_mul hβ4 huSq (sq_nonneg u) (by norm_num : (0 : ℝ) ≤ 4)
    simpa only [mul_one] using h
  nlinarith only [hNasq, hBetau, mul_nonneg (mul_nonneg hβ (sq_nonneg u)) (sq_nonneg φ)]

theorem normalized_inner_bound_of_minimum {n : ℕ} {β R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 5 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    ∀ u ∈ Ioc (0 : ℝ) 1, U.1 u ≤ U.1 1 * u := by
  obtain ⟨hφ, _, hEq⟩ := RadialVariation.classical_equations_of_minimum (by omega) hU hmin
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hP : ∀ u ∈ Ioc (0 : ℝ) 1,
      1 ≤ (n : ℝ) ^ 2 * U.2 u ^ 2 + β * u ^ 2 * (U.1 u ^ 2 - 1) := by
    intro u hu
    exact inner_scalar_coefficient_ge_one (by exact_mod_cast hn) hR hu.1 hu.2
      ((le_max_left _ _).trans (RadialMagnetic.lower_parabola_of_minimum
        (by omega) hβ hU hmin hR0 hE u hu.1)) hβ.le hβ4
  have heq : ∀ u ∈ Ioc (0 : ℝ) 1,
      u ^ 2 * deriv (deriv U.1) u + u * deriv U.1 u =
        ((n : ℝ) ^ 2 * U.2 u ^ 2 + β * u ^ 2 * (U.1 u ^ 2 - 1)) * U.1 u := by
    intro u hu
    have h := (hEq u hu.1).1
    field_simp [hu.1.ne'] at h ⊢
    nlinarith only [h]
  simpa only [div_one] using RadialOrigin.normalized_linear_bound_of_radial_equation hφ
    (by norm_num : (0 : ℝ) < 1) (hU.2.2.2.1 1 (by norm_num)).1
    (fun u hu => RadialCap.scalar_le_one_of_minimum hβ hU hmin u hu.1) hP heq

end GiantVortex.RadialCore
end
