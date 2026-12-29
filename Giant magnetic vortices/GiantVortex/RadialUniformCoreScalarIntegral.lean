module

public import GiantVortex.RadialCoreScalarIntegral
public import GiantVortex.CoreScalarIntegralPolynomial
public import GiantVortex.RadialUniformFullCoreScalar
public import GiantVortex.RadialCoarseRadiusBounds
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform physical far-core square-integral bounds for actual radial minimizers. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem exists_uniform_core_scalar_integral_bound (b : ℝ) (hb : 0 < b) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∃ N : ℕ, ∃ hN : 6 ≤ N,
      ∀ (n : ℕ) (hn : N ≤ n) (β : ℝ) (hβb : b ≤ β), β ≤ 4 →
      ∀ (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β U)
        (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (by omega) (hb.trans_le hβb) hU hmin
        4 * L ≤ R ∧ ∀ M ∈ Icc L (R / 4),
          MemLp (fun r => (1 + (R - r) ^ 2) * U.1 r) 2
            (volume.restrict (Ioc 0 (R - M))) ∧
          MemLp (deriv (deriv U.1)) 2 (volume.restrict (Ioc 0 (R - M))) ∧
          (∫ r in Ioc (0 : ℝ) (R - M),
            ((1 + (R - r) ^ 2) * U.1 r) ^ 2 + deriv (deriv U.1) r ^ 2) ≤
            C * R ^ 9 * Real.exp (-c * M ^ 2) := by
  obtain ⟨L, hL, c, hc, S, hS, N₀, hN₀, hcore⟩ :=
    RadialCore.exists_uniform_full_core_scalar_bounds_le b hb 4 (by norm_num)
  obtain ⟨cR, hcR, CR, _, N₁, _, hcoarse⟩ := RadialCore.exists_uniform_coarse_radius_bounds b hb
  let K : ℝ := cR⁻¹
  have hK : 0 < K := inv_pos.mpr hcR
  let A : ℝ := 4 + 161 * K ^ 4 + (K ^ 2 + 6) ^ 2
  have hA : 0 < A := by
    dsimp only [A]
    nlinarith only [pow_nonneg hK.le 4, sq_nonneg (K ^ 2 + 6)]
  refine ⟨L, hL, 2 * c, mul_pos (by norm_num) hc,
    A * S ^ 2, mul_pos hA (sq_pos_of_pos hS), max 6 (max N₀ N₁), le_max_left _ _, ?_⟩
  intro n hn β hβb hβ4 U hU hmin R
  have hchar := (radialMagneticRadius_characterization (show 2 ≤ n by omega)
    (hb.trans_le hβb) hU hmin R).mpr rfl
  have hC := hcore n (by omega) β hβb hβ4 U hU hmin R hchar.1 hchar.2
  have hnR : (n : ℝ) ≤ K * R ^ 2 :=
    ((le_div_iff₀ hcR).mpr (by
      simpa only [mul_comm] using
        (hcoarse n (by omega) β hβb hβ4 U hU hmin R hchar.1 hchar.2).1)).trans_eq
      ((div_eq_mul_inv (R ^ 2) cR).trans (mul_comm _ _))
  have hR4 : 4 ≤ R := by linarith only [hL, hC.1]
  refine ⟨hC.1, ?_⟩
  intro M hM
  obtain ⟨hw, h₂, hI⟩ := core_scalar_integrals_of_minimum (by omega) (hb.trans_le hβb)
    hβ4 hU hmin (by linarith only [hR4]) hchar.2
    (by linarith only [hR4, hM.2] : 1 ≤ R - M)
    (sub_le_self R (zero_le_one.trans (hL.trans hM.1)))
    (mul_nonneg hS.le (Real.exp_pos _).le) (hC.2 M hM)
  refine ⟨hw, h₂, (hI.trans (mul_le_mul_of_nonneg_right
    (core_scalar_integral_coefficient_le (by linarith only [hR4]) hK.le (Nat.cast_nonneg n) hnR)
    (sq_nonneg (S * Real.exp (-c * M ^ 2))))).trans_eq ?_⟩
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  rw [show -c * M ^ 2 + -c * M ^ 2 = -(2 * c) * M ^ 2 by ring]
  simp only [A, mul_assoc, mul_left_comm, mul_comm]

end GiantVortex.RadialOrigin
end
