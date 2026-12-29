module

public import GiantVortex.ExteriorBesselParameterDomain
public import GiantVortex.SaturatingBesselWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common large-radius threshold for the two rates and the exact
conversion of the global estimates to estimates at the cutoff. -/

public section
open Set
namespace GiantVortex.RadialExterior

/-- Neither the radius threshold nor the lower rate depends on the later
choice of a decay margin for the forcing. -/
theorem exists_saturating_bessel_parameters (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ β ∈ J,
      ∀ q : ℝ, q = Real.sqrt 2 ∨ q = Real.sqrt (2 * (β : ℝ)) →
      ρ ≤ q ∧ q ≤ 4 ∧ ∀ R : ℝ, R₀ ≤ R → 8 ≤ q * R := by
  by_cases hn : J.Nonempty
  · obtain ⟨ρ, hρ, hg⟩ :=
      exists_exterior_bessel_spectral_gap (closure J) hJ (hn.mono subset_closure)
    refine ⟨ρ, hρ, max 1 (8 / ρ), le_max_left _ _, ?_⟩
    intro β hβ q hq
    have hr := exterior_bessel_rate_margins (closure J) hρ hg β (subset_closure hβ)
    have h : ρ ≤ q ∧ q ≤ 4 := by
      rcases hq with rfl | rfl
      · exact ⟨hr.1, hr.2.1⟩
      · exact ⟨hr.2.2.1, hr.2.2.2.1⟩
    refine ⟨h.1, h.2, ?_⟩
    intro R hR
    have hR₀ := zero_le_one.trans ((le_max_left _ _).trans hR)
    exact ((div_le_iff₀' hρ).mp ((le_max_right _ _).trans hR)).trans
      (mul_le_mul_of_nonneg_right h.1 hR₀)
  · exact ⟨1, zero_lt_one, 1, le_rfl, fun β hβ => (hn ⟨β, hβ⟩).elim⟩

theorem saturating_weight_at_cutoff {K R : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    min ((1 + K - K) / (R + K)) 1 = 1 / (R + K) ∧ 1 / (R + K) ≤ 1 / R := by
  have hp := zero_lt_one.trans_le hR
  have he : R ≤ R + K := le_add_of_nonneg_right (zero_le_one.trans hK)
  rw [add_sub_cancel_right]
  exact ⟨min_eq_left ((div_le_one (hp.trans_le he)).mpr (hR.trans he)),
    div_le_div_of_nonneg_left zero_le_one hp he⟩

theorem saturating_mode_at_cutoff {K R C q x : ℝ}
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hx : Real.exp (q * K) * |x| ≤ C * min ((1 + K - K) / (R + K)) 1) :
    |x| ≤ C / R := by
  have h := saturating_weight_at_cutoff hK hR
  rw [h.1] at hx
  have he := Real.one_le_exp_iff.mpr (mul_nonneg hq (zero_le_one.trans hK))
  exact (le_mul_of_one_le_left (abs_nonneg _) he).trans (hx.trans
    ((mul_le_mul_of_nonneg_left h.2 hC).trans_eq (by ring)))

theorem saturating_green_rate {K R C M q δ y x : ℝ}
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hy : K ≤ y) (hC : 0 ≤ C) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hx : |x| ≤ C * M * min ((1 + y - K) / (R + K)) 1 * Real.exp (-(q + 4 * δ) * y)) :
    |x| ≤ C * M * min ((1 + y - K) / (R + K)) 1 * Real.exp (-(q + 2 * δ) * y) := by
  have hy₀ := (zero_le_one.trans hK).trans hy
  have hw := (div_nonneg zero_le_one (add_nonneg (zero_le_one.trans hR) hy₀)).trans
    (saturating_weight_reciprocal K R y hK hR hy)
  exact hx.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hδ]) hy₀))
    (mul_nonneg (mul_nonneg hC hM) hw))

theorem saturating_green_at_cutoff {K R C M q δ x : ℝ}
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hC : 0 ≤ C) (hM : 0 ≤ M) (hq : 0 ≤ q) (hδ : 0 < δ)
    (hx : |x| ≤ C * M * min ((1 + K - K) / (R + K)) 1 * Real.exp (-(q + 2 * δ) * K)) :
    |x| ≤ C * M / R := by
  have h := saturating_weight_at_cutoff hK hR
  rw [h.1] at hx
  have hp : 0 ≤ C * M := mul_nonneg hC hM
  have hw : 0 ≤ 1 / (R + K) := div_nonneg zero_le_one (by linarith only [hK, hR])
  have he := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ q + 2 * δ))
      (zero_le_one.trans hK))
  exact hx.trans ((mul_le_of_le_one_right (mul_nonneg hp hw) he).trans
    ((mul_le_mul_of_nonneg_left h.2 hp).trans_eq (by ring)))

end GiantVortex.RadialExterior
end
