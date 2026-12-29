module

public import GiantVortex.RadialUniformMiddleScalarJets
public import GiantVortex.RadialScalarTailMembership
public import GiantVortex.ScalarGaussianTailIntegral
import Mathlib.Tactic.Linarith

/-! Actual middle-core scalar graph integrals, uniform before choosing degree and minimizer. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialOrigin

theorem exists_uniform_middle_scalar_integral_bound (b : ℝ) (hb : 0 < b) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∃ D : ℝ, 0 < D ∧
      ∃ N : ℕ, ∃ hN : 5 ≤ N,
      ∀ (n : ℕ) (hn : N ≤ n) (β : ℝ) (hβb : b ≤ β), β ≤ 4 →
      ∀ (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β U)
        (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (by omega) (hb.trans_le hβb) hU hmin
        let F : ℝ → ℝ := fun η => (1 + η ^ 2) * (if η < R then U.1 (R - η) else 0)
        let F₂ : ℝ → ℝ := fun η => if η < R then deriv (deriv U.1) (R - η) else 0
        ∀ M T : ℝ, L ≤ M → T ≤ R / 4 →
          MemLp F 2 (volume.restrict (Ioc M T)) ∧
          MemLp F₂ 2 (volume.restrict (Ioc M T)) ∧
          (∫ η in Ioc M T, F η ^ 2 + F₂ η ^ 2) ≤ D * Real.exp (-c * M ^ 2) := by
  obtain ⟨L, hL, c, hc, C, hC, N, hN, hpoint⟩ :=
    exists_uniform_middle_scalar_jet_bound b hb
  have hD : 0 ≤ 32 * C ^ 2 * ∫ x in Ici (1 : ℝ), x ^ 4 * Real.exp (-c * x ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C))
      (RadialCore.gaussian_moment_nonneg 4 c zero_le_one)
  refine ⟨L, hL, c, hc,
    1 + 32 * C ^ 2 * ∫ x in Ici (1 : ℝ), x ^ 4 * Real.exp (-c * x ^ 2),
    by linarith only [hD], N, hN, ?_⟩
  intro n hn β hβb hβ4 U hU hmin R F F₂ M T hLM hTR
  have hmem := scalar_tail_memLp_of_minimum (show 2 ≤ n by omega)
    (hb.trans_le hβb) hU hmin (zero_le_one.trans (hL.trans hLM))
  have hF : MemLp F 2 (volume.restrict (Ioc M T)) :=
    hmem.1.mono_measure (Measure.restrict_mono_set volume Ioc_subset_Ioi_self)
  have hF₂ : MemLp F₂ 2 (volume.restrict (Ioc M T)) :=
    hmem.2.mono_measure (Measure.restrict_mono_set volume Ioc_subset_Ioi_self)
  have hbound : ∀ η ∈ Ioc M T,
      |F η| ≤ C * (1 + η) ^ 2 * Real.exp (-c * η ^ 2) ∧
      |F₂ η| ≤ C * (1 + η) ^ 2 * Real.exp (-c * η ^ 2) := by
    intro η hη
    have hηR : η < R := by linarith only [hL, hLM, hη.1, hη.2, hTR]
    simpa only [F, F₂, ite_eq_left hηR] using
      hpoint n hn β hβb hβ4 U hU hmin η ⟨hLM.trans hη.1.le, hη.2.trans hTR⟩
  exact ⟨hF, hF₂,
    (IntervalCalculus.scalar_gaussian_pair_integral_le measurableSet_Ioc
      (fun _ hx => hx.1.le) (hL.trans hLM) hC.le hc hF hF₂ hbound).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)⟩

end GiantVortex.RadialOrigin
end
