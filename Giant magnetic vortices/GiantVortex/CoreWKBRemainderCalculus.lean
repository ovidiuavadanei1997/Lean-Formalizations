module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A single explicit quotient remainder, independent of auxiliary error choices. -/

public section
open Set
namespace GiantVortex.CoreWKB

theorem one_add_correction {I : Set ℝ} {p e : ℝ → ℝ} {a : ℝ}
    (hp : ∀ x ∈ I, 0 < p x) (hc : ContDiffOn ℝ 1 e I) (ha : a ≤ 1)
    (he : ∀ x ∈ I, |e x| + |derivWithin e I x| / p x ≤ a) :
    ContDiffOn ℝ 1 (fun x => 1 + e x) I ∧
      (∀ x ∈ I, |1 + e x| ≤ 3) ∧
      ∀ x ∈ I, |(1 + e x) - 1| + |derivWithin (fun t => 1 + e t) I x| / p x ≤ a := by
  refine ⟨contDiffOn_const.add hc, ?_, ?_⟩
  · intro x hx
    have hnonneg := div_nonneg (abs_nonneg (derivWithin e I x)) (hp x hx).le
    have hv : |e x| ≤ 1 := by linarith only [he x hx, hnonneg, ha]
    have htriangle := abs_add_le (1 : ℝ) (e x)
    norm_num only [abs_one] at htriangle
    linarith only [htriangle, hv]
  · intro x hx
    simpa only [add_sub_cancel_left, derivWithin_const_add] using he x hx

theorem quotient_correction_of_factorization {I : Set ℝ} {Φ H e p : ℝ → ℝ} {a : ℝ}
    (hH : ∀ x ∈ I, H x ≠ 0) (hc : ContDiffOn ℝ 1 e I)
    (hrep : ∀ x ∈ I, Φ x = H x * (1 + e x))
    (he : ∀ x ∈ I, |e x| + |derivWithin e I x| / p x ≤ a) :
    let r : ℝ → ℝ := fun x => Φ x / H x - 1
    ContDiffOn ℝ 1 r I ∧
      (∀ x ∈ I, Φ x = H x * (1 + r x)) ∧
      ∀ x ∈ I, |r x| + |derivWithin r I x| / p x ≤ a := by
  have heq' : ∀ x ∈ I, Φ x / H x - 1 = e x := by
    intro x hx
    rw [hrep x hx]
    field_simp [hH x hx]
    simp only [add_sub_cancel_left]
  have heq : EqOn (fun x => Φ x / H x - 1) e I := heq'
  refine ⟨hc.congr heq, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [heq' x hx]
    exact hrep x hx
  · intro x hx
    dsimp only
    rw [heq' x hx, derivWithin_congr heq (heq hx)]
    exact he x hx

end GiantVortex.CoreWKB
end
