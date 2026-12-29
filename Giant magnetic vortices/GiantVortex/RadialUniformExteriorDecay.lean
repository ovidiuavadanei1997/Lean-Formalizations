module

public import GiantVortex.RadialUniformExteriorEntry
public import GiantVortex.RadialScalarExteriorDecay
import GiantVortex.InterfaceParameterWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform exterior value decay for every actual minimizer. No exterior
entry, positivity, regularity or decay estimate is an input premise. -/

public section
open Set
namespace GiantVortex.RadialExterior

theorem exists_uniform_exterior_decay
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        1 ≤ R + K ∧ ∀ u ∈ Ici (R + K),
          0 ≤ (n : ℝ) / u * U.2 u ∧
          (n : ℝ) / u * U.2 u ≤ C * Real.exp (-c * (u - (R + K))) ∧
          0 ≤ 1 - U.1 u ∧ 1 - U.1 u ≤ C * Real.exp (-c * (u - (R + K))) := by
  obtain ⟨b, _, hb, _, _, hβlo⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  obtain ⟨K, hK, N, hN, hentry⟩ := exists_uniform_exterior_entry J hJ
  let c : ℝ := min (1 / 2) (Real.sqrt b / 2)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hcHalf : c ≤ 1 / 2 := min_le_left _ _
  have hcsq : c ^ 2 ≤ b / 4 := by
    have hh := sq_le_sq₀ hc.le (by positivity : 0 ≤ Real.sqrt b / 2) |>.mpr (min_le_right _ _)
    have hs := Real.sq_sqrt hb.le
    nlinarith only [hh, hs]
  let C : ℝ := 1 + 2 / b
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨K, hK, c, hc, C, zero_lt_one.trans_le hC1, N, hN, ?_⟩
  intro β hβ n hn U hU hmin R
  obtain ⟨hρ, hp, hΓ⟩ := hentry β hβ n hn U hU hmin
  change 1 ≤ R + K at hρ
  have hρ0 : 0 < R + K := zero_lt_one.trans_le hρ
  have hn1 : 1 ≤ n := (by decide : 1 ≤ 2).trans (hN.trans hn)
  have hmag := magnetic_exponential_bound_of_entry hn1 β.property.1 hU hmin hρ0 hp
  have hmag1 : ∀ u ∈ Ici (R + K), (n : ℝ) / u * U.2 u ≤
      (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (u - (R + K))) := by
    intro u hu
    exact (hmag u hu).2.trans (mul_le_mul_of_nonneg_right hΓ (Real.exp_pos _).le)
  have hscalar := scalar_exponential_bound_of_entry hn1 hb
    (hβlo β (subset_closure hβ)) hU hmin hρ0 hp zero_le_one hc
    (hcHalf.trans (by norm_num)) hcsq hmag1
  refine ⟨hρ, ?_⟩
  intro u hu
  have hexp : Real.exp (-(1 / 2 : ℝ) * (u - (R + K))) ≤
      Real.exp (-c * (u - (R + K))) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg
      (mul_le_mul_of_nonneg_right hcHalf (sub_nonneg.mpr hu))
  refine ⟨(hmag u hu).1, ?_, (hscalar u hu).1, ?_⟩
  · exact (hmag1 u hu).trans (mul_le_mul hC1 hexp (Real.exp_pos _).le
      (zero_le_one.trans hC1))
  · simpa only [one_pow, mul_one, C] using (hscalar u hu).2

end GiantVortex.RadialExterior
end
