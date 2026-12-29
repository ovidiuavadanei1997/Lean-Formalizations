module

public import GiantVortex.InterfaceSpectralRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The gap in Lemma 8.1 supplies rates and a common near-vacuum margin. -/

public section
open Set
namespace GiantVortex.RadialExterior

/-- The literal infimum gap controls both reduced rates at every parameter. -/
theorem exterior_entry_rate_gap (J : Set (Ioo (0 : ℝ) 4)) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))))
    (β : Ioo (0 : ℝ) 4) (hβ : β ∈ J) :
    4 * ρ < Real.sqrt 2 ∧ 4 * ρ < Real.sqrt (2 * (β : ℝ)) ∧
    0 < Real.sqrt 2 - ρ ∧ 0 < Real.sqrt (2 * (β : ℝ)) - ρ ∧
    Real.sqrt (2 * (β : ℝ)) - ρ < 2 * (Real.sqrt 2 - ρ) := by
  have hb : BddBelow (Set.range (fun b : J =>
      min (Real.sqrt (2 * (b.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (b.val : ℝ)))) ) := by
    refine ⟨0, ?_⟩
    rintro x ⟨b, rfl⟩
    apply le_min (Real.sqrt_nonneg _)
    have h := InterfaceSpectralRates.mass_lt_twice_sqrt_two b.val 0
    change Real.sqrt (2 * (b.val : ℝ)) < 2 * Real.sqrt 2 at h
    exact sub_nonneg.mpr h.le
  have hg := hgap.trans_le (csInf_le hb (Set.mem_range_self (⟨β, hβ⟩ : J)))
  have hμ := hg.trans_le (min_le_left _ _)
  have hmμ := hg.trans_le (min_le_right _ _)
  have hm : 4 * ρ < Real.sqrt 2 := by linarith only [hμ, hmμ]
  exact ⟨hm, hμ, by linarith only [hm, hρ], by linarith only [hμ, hρ],
    by linarith only [hmμ, hρ]⟩

/-- One explicit small entry tolerance yields a positive margin for both operators. -/
theorem exterior_entry_margins (β : Ioo (0 : ℝ) 4) {ρ t : ℝ}
    (hρ : 0 < ρ) (hm : 4 * ρ < Real.sqrt 2)
    (hμ : 4 * ρ < Real.sqrt (2 * (β : ℝ)))
    (ht : t ∈ Icc (1 - min (1 / 4 : ℝ) (ρ ^ 2 / 100)) 1) :
    ρ ^ 2 ≤ 2 * t ^ 2 - (Real.sqrt 2 - ρ) ^ 2 ∧
    ρ ^ 2 ≤ (β : ℝ) * t * (1 + t) - (Real.sqrt (2 * (β : ℝ)) - ρ) ^ 2 := by
  let ε := min (1 / 4 : ℝ) (ρ ^ 2 / 100)
  have he : 0 ≤ ε := le_min (by norm_num) (div_nonneg (sq_nonneg _) (by norm_num))
  have heρ : ε ≤ ρ ^ 2 / 100 := min_le_right _ _
  have htlow : 1 - ε ≤ t := ht.1
  have htpoly : 2 - 3 * ε ≤ t * (1 + t) := by
    nlinarith only [sq_nonneg (t - 1), htlow]
  have hscalar : 2 * (β : ℝ) - 12 * ε ≤ (β : ℝ) * t * (1 + t) := by
    have hmul := mul_le_mul_of_nonneg_left htpoly β.property.1.le
    have hbe := mul_le_mul_of_nonneg_right β.property.2.le he
    nlinarith only [hmul, hbe]
  have hmr := mul_lt_mul_of_pos_right hm hρ
  have hμr := mul_lt_mul_of_pos_right hμ hρ
  have hm2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hμ2 := Real.sq_sqrt (show 0 ≤ 2 * (β : ℝ) from mul_nonneg (by norm_num) β.property.1.le)
  constructor
  · nlinarith only [hmr, hm2, heρ, htlow, sq_nonneg (t - 1), sq_nonneg ρ]
  · nlinarith only [hμr, hμ2, heρ, hscalar, sq_nonneg ρ]

end GiantVortex.RadialExterior
end
