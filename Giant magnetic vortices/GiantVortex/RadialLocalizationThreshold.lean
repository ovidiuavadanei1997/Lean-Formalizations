module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Quantitative implementation of the successive cutoff and degree choices. -/

public section
namespace GiantVortex.RadialLocalization

theorem exists_cutoff_degree_threshold {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ L : ℝ, 2 ≤ L ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      C * (1 / Real.sqrt (n : ℝ) + 1 / L + L ^ 2 / (n : ℝ)) < δ ^ 2 := by
  let Q : ℝ := 6 * C / δ ^ 2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let L : ℝ := max 2 Q
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hL2
  have hQL : Q ≤ L := le_max_right _ _
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (Q ^ 2) (Q * L ^ 2))
  refine ⟨L, hL2, max 2 N₀, le_max_left _ _, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlarge : max (Q ^ 2) (Q * L ^ 2) ≤ (n : ℝ) :=
    hN₀.trans (by exact_mod_cast (le_max_right 2 N₀).trans hn)
  have hQn : Q ^ 2 ≤ (n : ℝ) := (le_max_left _ _).trans hlarge
  have hQLn : Q * L ^ 2 ≤ (n : ℝ) := (le_max_right _ _).trans hlarge
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hQs : Q ≤ Real.sqrt (n : ℝ) := (sq_le_sq₀ hQ.le hsn.le).mp (by
    rw [Real.sq_sqrt hnpos.le]
    exact hQn)
  have hQeq : Q * δ ^ 2 = 6 * C := by dsimp [Q]; field_simp
  have h1 : C / Real.sqrt (n : ℝ) ≤ δ ^ 2 / 6 := (div_le_iff₀ hsn).mpr (by
    have h := mul_le_mul_of_nonneg_right hQs (sq_nonneg δ)
    rw [hQeq] at h
    nlinarith only [h])
  have h2 : C / L ≤ δ ^ 2 / 6 := (div_le_iff₀ hL).mpr (by
    have h := mul_le_mul_of_nonneg_right hQL (sq_nonneg δ)
    rw [hQeq] at h
    nlinarith only [h])
  have h3 : C * L ^ 2 / (n : ℝ) ≤ δ ^ 2 / 6 := (div_le_iff₀ hnpos).mpr (by
    have h := mul_le_mul_of_nonneg_right hQLn (sq_nonneg δ)
    have heq : Q * L ^ 2 * δ ^ 2 = 6 * C * L ^ 2 := by
      calc
        Q * L ^ 2 * δ ^ 2 = (Q * δ ^ 2) * L ^ 2 := by ring
        _ = 6 * C * L ^ 2 := by rw [hQeq]
    rw [heq] at h
    nlinarith only [h])
  calc
    C * (1 / Real.sqrt (n : ℝ) + 1 / L + L ^ 2 / (n : ℝ)) =
        C / Real.sqrt (n : ℝ) + C / L + C * L ^ 2 / (n : ℝ) := by ring
    _ ≤ δ ^ 2 / 6 + δ ^ 2 / 6 + δ ^ 2 / 6 := add_le_add (add_le_add h1 h2) h3
    _ < δ ^ 2 := by nlinarith only [sq_pos_of_pos hδ]

end GiantVortex.RadialLocalization
end
