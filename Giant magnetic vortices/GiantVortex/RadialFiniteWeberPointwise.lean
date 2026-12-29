module

public import GiantVortex.RadialFiniteWeberSymbolCalculus
public import GiantVortex.RadialFiniteWeberFirstBound
public import GiantVortex.RadialFiniteWeberSecondBound
public import GiantVortex.RadialFiniteWeberWeightedMajorant
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Explicit consumption of differentiated-square cancellation in the weighted majorant. -/

public section
open Set
namespace GiantVortex.RadialFiniteWeber

theorem symbol_pointwise_bounds {L T R β K : ℝ} {Φ Γ p : ℝ → ℝ}
    (hL : 0 < L) (hLT : L < T) (hK : 0 ≤ K)
    (hβ : 0 ≤ β) (hβ4 : β ≤ 4)
    (hp : ContDiffOn ℝ 2 p (Icc L T)) (hΓ : ContDiffOn ℝ 2 Γ (Icc L T))
    (hsq : ∀ η ∈ Icc L T, p η ^ 2 = Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2))
    (hdata : ∀ η ∈ Icc L T,
      1 ≤ R - η ∧ 1 ≤ p η ∧ 0 ≤ Γ η ∧ Γ η ≤ 2 * p η ∧ η ≤ K * p η ∧
      |derivWithin Γ (Icc L T) η| ≤ K ∧
      η * |derivWithin (derivWithin Γ (Icc L T)) (Icc L T) η| ≤ K ∧
      η ^ 2 * (Φ η) ^ 2 ≤ K) :
    ∀ η ∈ Icc L T,
      |derivWithin p (Icc L T) η| / (p η) ^ 2 ≤ (2 * K + 1) * K ^ 2 / L ^ 2 ∧
      β * (Φ η) ^ 2 / p η + (derivWithin p (Icc L T) η) ^ 2 / (p η) ^ 3 +
        |derivWithin (derivWithin p (Icc L T)) (Icc L T) η| / (p η) ^ 2 ≤
          (4 * K * K + (2 * K + 1) ^ 2 * K ^ 3 +
            (6 * K + 5 * K ^ 3 + 2 * K ^ 2) * K ^ 2) / η ^ 3 := by
  have hs : UniqueDiffOn ℝ (Icc L T) := uniqueDiffOn_Icc hLT
  have hR : ∀ η ∈ Icc L T, R - η ≠ 0 := fun η hη => (zero_lt_one.trans_le (hdata η hη).1).ne'
  intro η hη
  obtain ⟨hr, hpone, hΓ₀, hΓp, hscale, hΓ₁, hΓ₂, hΦ⟩ := hdata η hη
  have hη₀ : 0 < η := hL.trans_le hη.1
  have hp₀ : 0 < p η := zero_lt_one.trans_le hpone
  have hfirst := radial_symbol_first_relation hs hp hΓ hR hsq hη
  have hfirst_bound := first_symbol_bound hr hpone hΓ₀ hΓp hK hΓ₁ hfirst
  have hnormalized := normalized_first_symbol_bound hL hp₀ hη.1 hscale (by positivity : 0 ≤ 2 * K + 1) hfirst_bound
  have hcancel := radial_symbol_second_deriv hs hp hΓ hR hsq hη hp₀.ne'
  have hsecond_bound := weighted_second_symbol_bound hη₀ hr hpone hΓ₀ hΓp hK hscale hβ hβ4 hΓ₁ hΓ₂ hcancel
  have hweighted := weighted_three_term_bound hη₀ hp₀ hscale hβ hβ4 hK hK (by positivity : 0 ≤ 2 * K + 1) (by positivity : 0 ≤ 6 * K + 5 * K ^ 3 + 2 * K ^ 2) hΦ hfirst_bound hsecond_bound
  exact ⟨hnormalized, hweighted⟩

end GiantVortex.RadialFiniteWeber
end
