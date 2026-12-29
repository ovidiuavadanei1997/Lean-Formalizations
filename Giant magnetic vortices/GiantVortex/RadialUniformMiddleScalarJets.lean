module

public import GiantVortex.RadialScalarMiddleJets
public import GiantVortex.RadialUniformCoreJets
public import GiantVortex.RadialCoarseRadiusBounds
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform polynomial-Gaussian majorant for both scalar graph components in the middle core. -/

public section
open Set
namespace GiantVortex.RadialOrigin

theorem exists_uniform_middle_scalar_jet_bound (b : ℝ) (hb : 0 < b) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∃ N : ℕ, ∃ hN : 5 ≤ N,
      ∀ (n : ℕ) (hn : N ≤ n) (β : ℝ) (hβb : b ≤ β), β ≤ 4 →
      ∀ (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β U)
        (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (by omega) (hb.trans_le hβb) hU hmin
        ∀ η ∈ Icc L (R / 4),
          |(1 + η ^ 2) * U.1 (R - η)| ≤ C * (1 + η) ^ 2 * Real.exp (-c * η ^ 2) ∧
          |deriv (deriv U.1) (R - η)| ≤ C * (1 + η) ^ 2 * Real.exp (-c * η ^ 2) := by
  obtain ⟨L₀, _, c, hc, S, hS, N₀, hN₀, hcore⟩ :=
    RadialCore.exists_uniform_core_jet_bounds_le b hb 4 (by norm_num)
  obtain ⟨cR, hcR, CR, _, N₁, _, hcoarse⟩ := RadialCore.exists_uniform_coarse_radius_bounds b hb
  let K : ℝ := cR⁻¹
  have hK : 0 < K := inv_pos.mpr hcR
  let G : ℝ := S + 2 * K
  have hG : 0 < G := add_pos hS (mul_pos (by norm_num) hK)
  refine ⟨max 1 L₀, le_max_left _ _, c, hc, (G ^ 2 + 5) * S,
    mul_pos (by nlinarith only [sq_nonneg G]) hS, max N₀ N₁, hN₀.trans (le_max_left _ _), ?_⟩
  intro n hn β hβb hβ4 U hU hmin R η hη
  have hchar := (radialMagneticRadius_characterization (show 2 ≤ n by omega)
    (hb.trans_le hβb) hU hmin R).mpr rfl
  have hp := hcore n (by omega) β hβb hβ4 U hU hmin R hchar.1 hchar.2 η
    ⟨(le_max_right 1 L₀).trans hη.1, hη.2⟩
  have hη1 : 1 ≤ η := (le_max_left 1 L₀).trans hη.1
  have hnR : (n : ℝ) ≤ K * R ^ 2 :=
    ((le_div_iff₀ hcR).mpr (by
      simpa only [mul_comm] using
        (hcoarse n (by omega) β hβb hβ4 U hU hmin R hchar.1 hchar.2).1)).trans_eq
      ((div_eq_mul_inv (R ^ 2) cR).trans (mul_comm _ _))
  have he : Real.exp (-c * η ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg η))
  have hmag : |(n : ℝ) / (R - η) * U.2 (R - η)| ≤ G * (1 + η) :=
    magnetic_bound_of_core_error (Nat.cast_nonneg n) hchar.1 (zero_le_one.trans hη1)
      (by linarith only [hchar.1, hη.2]) hS.le hK.le he hnR hp.2.2.2.2.1
  have hfirst : U.1 (R - η) + |deriv U.1 (R - η)| / (1 + η) ≤ S * Real.exp (-c * η ^ 2) := by
    simpa only [deriv_comp_const_sub, abs_neg] using hp.1
  have hj := scalar_middle_jets_of_minimum (by omega) (hb.trans_le hβb) hβ4 hU hmin
    (by linarith only [hη1, hη.2] : 1 ≤ R - η) (zero_le_one.trans hη1)
    (mul_nonneg hS.le (Real.exp_pos _).le) hG.le hfirst hmag
  have hw := hj.1.trans (le_mul_of_one_le_left
    (mul_nonneg (sq_nonneg (1 + η)) (mul_nonneg hS.le (Real.exp_pos _).le))
    (show 1 ≤ G ^ 2 + 5 by nlinarith only [sq_nonneg G]))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using And.intro hw hj.2

end GiantVortex.RadialOrigin
end
