module

public import GiantVortex.RadialTrueOverlapJets
import Mathlib.Tactic.NormNum

/-! Literal square-root symbol identities in genuine ordinary jets on the overlap. -/

public section
open Set
namespace GiantVortex.RadialTrueOverlap

theorem positive_symbol_ordinary_relations {Γ : ℝ → ℝ} {β R L T : ℝ}
    (hLT : L < T) (hTR : T < R) (hΓ : ContDiffOn ℝ 2 Γ (Iio R))
    (hp : ∀ x ∈ Icc L T, 0 < Real.sqrt (Γ x ^ 2 - β - 1 / (4 * (R - x) ^ 2))) :
    let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2))
    (∀ x ∈ Icc L T, derivWithin p (Icc L T) x = deriv p x ∧
      derivWithin (derivWithin p (Icc L T)) (Icc L T) x = deriv (deriv p) x) ∧
    ∀ x ∈ Icc L T,
      p x ^ 2 = Γ x ^ 2 - β - 1 / (4 * (R - x) ^ 2) ∧
      p x * deriv p x = Γ x * deriv Γ x - 1 / (4 * (R - x) ^ 3) ∧
      deriv (deriv p) x =
        Γ x * deriv (deriv Γ) x / p x -
        (β + 1 / (4 * (R - x) ^ 2)) * (deriv Γ x) ^ 2 / (p x) ^ 3 +
        Γ x * deriv Γ x / (2 * (R - x) ^ 3 * (p x) ^ 3) -
        1 / (16 * (R - x) ^ 6 * (p x) ^ 3) -
        3 / (4 * (R - x) ^ 4 * p x) := by
  let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2))
  have hq : ∀ x ∈ Icc L T, 0 < Γ x ^ 2 - β - 1 / (4 * (R - x) ^ 2) := fun x hx => Real.sqrt_pos.mp (hp x hx)
  have hr : ∀ x ∈ Icc L T, R - x ≠ 0 := fun x hx => (sub_pos.mpr (hx.2.trans_lt hTR)).ne'
  have hΓclosed : ContDiffOn ℝ 2 Γ (Icc L T) := hΓ.mono (fun x hx => hx.2.trans_lt hTR)
  have hpc : ContDiffOn ℝ 2 p (Icc L T) := RadialFiniteWeber.positive_symbol_contDiffOn hΓclosed hr hq
  have hsq : ∀ x ∈ Icc L T, p x ^ 2 = Γ x ^ 2 - β - 1 / (4 * (R - x) ^ 2) := fun x hx => Real.sq_sqrt (hq x hx).le
  have hpjets : ∀ x ∈ Icc L T, derivWithin p (Icc L T) x = deriv p x ∧ derivWithin (derivWithin p (Icc L T)) (Icc L T) x = deriv (deriv p) x := positive_symbol_closed_jets hLT hTR hΓ hp
  have hΓjets := RadialFiniteWeber.closed_jets_eq_deriv hLT hTR hΓ
  refine ⟨hpjets, ?_⟩
  intro x hx
  have hfirst := RadialFiniteWeber.radial_symbol_first_relation (uniqueDiffOn_Icc hLT) hpc hΓclosed hr hsq hx
  have hsecond := RadialFiniteWeber.radial_symbol_second_deriv (uniqueDiffOn_Icc hLT) hpc hΓclosed hr hsq hx (hp x hx).ne'
  change p x ^ 2 = _ ∧ p x * deriv p x = _ ∧ deriv (deriv p) x = _
  refine ⟨hsq x hx, ?_, ?_⟩
  · simpa only [(hpjets x hx).1, (hΓjets x hx).1] using hfirst
  simpa only [(hpjets x hx).2, (hΓjets x hx).1, (hΓjets x hx).2] using hsecond

end GiantVortex.RadialTrueOverlap
end
