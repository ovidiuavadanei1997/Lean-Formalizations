module

public import GiantVortex.RadialFiniteWeberComparison
public import GiantVortex.RadialFiniteWeberProfiles
public import GiantVortex.RadialFiniteWeberPointwise
public import GiantVortex.RadialFiniteWeberWindowIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Positive radial symbol and its three-term/error integrals on a genuine closed overlap. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialFiniteWeber

theorem positive_symbol_window {L T R β K : ℝ} {Φ Γ : ℝ → ℝ}
    (hL : 1 ≤ L) (hLT : L < T) (hTR : T < R) (hK : 1 ≤ K)
    (hβ : 0 ≤ β) (hβ4 : β ≤ 4)
    (hΦ : ContDiffOn ℝ 2 Φ (Icc L T)) (hΓ : ContDiffOn ℝ 2 Γ (Iio R))
    (hdata : ∀ η ∈ Icc L T,
      1 ≤ R - η ∧ 4 ≤ Γ η ∧ η ≤ K * (Γ η / 2) ∧
      |deriv Γ η| ≤ K ∧ η * |deriv (deriv Γ) η| ≤ K ∧ η ^ 2 * (Φ η) ^ 2 ≤ K) :
    let p : ℝ → ℝ := fun η => Real.sqrt ((Γ η) ^ 2 - β - 1 / (4 * (R - η) ^ 2))
    (∀ η ∈ Icc L T, 0 < p η) ∧ ContDiffOn ℝ 2 p (Icc L T) ∧
    (∀ η ∈ Icc L T,
      |derivWithin p (Icc L T) η| / (p η) ^ 2 ≤ (2 * K + 1) * K ^ 2 / L ^ 2) ∧
    (∫ η in L..T,
      β * (Φ η) ^ 2 / p η + (derivWithin p (Icc L T) η) ^ 2 / (p η) ^ 3 +
        |derivWithin (derivWithin p (Icc L T)) (Icc L T) η| / (p η) ^ 2) ≤
          (4 * K * K + (2 * K + 1) ^ 2 * K ^ 3 +
            (6 * K + 5 * K ^ 3 + 2 * K ^ 2) * K ^ 2) / (2 * L ^ 2) ∧
    (∫ η in L..T,
      |β * (Φ η) ^ 2 - (3 / 4 : ℝ) * (derivWithin p (Icc L T) η) ^ 2 / (p η) ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc L T)) (Icc L T) η / p η| / p η) ≤
          (4 * K * K + (2 * K + 1) ^ 2 * K ^ 3 +
            (6 * K + 5 * K ^ 3 + 2 * K ^ 2) * K ^ 2) / (2 * L ^ 2) := by
  let p : ℝ → ℝ := fun η => Real.sqrt ((Γ η) ^ 2 - β - 1 / (4 * (R - η) ^ 2))
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hcompare : ∀ η ∈ Icc L T, 0 < p η ∧ Γ η / 2 ≤ p η ∧ p η ≤ Γ η := fun η hη => symbol_comparison (hdata η hη).2.1 hβ hβ4 (hdata η hη).1
  have hppos : ∀ η ∈ Icc L T, 0 < p η := fun η hη => (hcompare η hη).1
  have hq : ∀ η ∈ Icc L T, 0 < (Γ η) ^ 2 - β - 1 / (4 * (R - η) ^ 2) := fun η hη => Real.sqrt_pos.mp (hppos η hη)
  have hR : ∀ η ∈ Icc L T, R - η ≠ 0 := fun η hη => (zero_lt_one.trans_le (hdata η hη).1).ne'
  have hΓclosed : ContDiffOn ℝ 2 Γ (Icc L T) := hΓ.mono (fun η hη => hη.2.trans_lt hTR)
  have hp : ContDiffOn ℝ 2 p (Icc L T) := positive_symbol_contDiffOn hΓclosed hR hq
  have hsq : ∀ η ∈ Icc L T, (p η) ^ 2 = (Γ η) ^ 2 - β - 1 / (4 * (R - η) ^ 2) := fun η hη => Real.sq_sqrt (hq η hη).le
  have hjets := closed_jets_eq_deriv hLT hTR hΓ
  have htransfer : ∀ η ∈ Icc L T, 1 ≤ p η ∧ 0 ≤ Γ η ∧ Γ η ≤ 2 * p η ∧ η ≤ K * p η := fun η hη => symbol_scale_transfer (hdata η hη).2.1 (hcompare η hη).2.1 hK₀ (hdata η hη).2.2.1
  have hdata' : ∀ η ∈ Icc L T, 1 ≤ R - η ∧ 1 ≤ p η ∧ 0 ≤ Γ η ∧ Γ η ≤ 2 * p η ∧ η ≤ K * p η ∧ |derivWithin Γ (Icc L T) η| ≤ K ∧ η * |derivWithin (derivWithin Γ (Icc L T)) (Icc L T) η| ≤ K ∧ η ^ 2 * (Φ η) ^ 2 ≤ K := fun η hη => ⟨(hdata η hη).1, (htransfer η hη).1, (htransfer η hη).2.1, (htransfer η hη).2.2.1, (htransfer η hη).2.2.2, (congrArg abs (hjets η hη).1).le.trans (hdata η hη).2.2.2.1, (congrArg (fun z : ℝ => η * |z|) (hjets η hη).2).le.trans (hdata η hη).2.2.2.2.1, (hdata η hη).2.2.2.2.2⟩
  have hpoint := symbol_pointwise_bounds hL₀ hLT hK₀ hβ hβ4 hp hΓclosed hsq hdata'
  have hD : 0 ≤ 4 * K * K + (2 * K + 1) ^ 2 * K ^ 3 + (6 * K + 5 * K ^ 3 + 2 * K ^ 2) * K ^ 2 := by positivity
  have hint := symbol_window_integrals hL₀ hLT hD hβ hΦ hp hppos (fun η hη => (hpoint η hη).2)
  exact ⟨hppos, hp, (fun η hη => (hpoint η hη).1), hint.1, hint.2⟩

end GiantVortex.RadialFiniteWeber
end
