module

public import GiantVortex.RightTailJetPropagation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open scoped ContDiff

namespace GiantVortex.RightTailRelativeJets

/-- Multiplying all additive remainder jets by the homogeneous exponential
preserves the one common positive gap; only finite-order constants change. -/
theorem exists_uniform_weighted_product_jet_bound {I : Type*}
    (w : I → ℝ → ℝ) (mu : I → ℝ) (kappa M Y : ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hmu : ∀ i, 0 ≤ mu i) (hmuM : ∀ i, mu i ≤ M) (hM : 1 ≤ M)
    (hbound : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (w i) y| ≤ C * Real.exp (-(mu i + kappa) * y)) :
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (fun t => Real.exp (mu i * t) * w i t) y| ≤
        C * Real.exp (-kappa * y) := by
  have hfinite := RightTailJetPropagation.exists_uniform_finite_bound
    (fun i j y => iteratedDeriv j (w i) y)
    (fun i y => Real.exp (-(mu i + kappa) * y)) Y
    (fun _ _ => (Real.exp_pos _).le) hbound
  intro j
  obtain ⟨C, hC, hb⟩ := hfinite j
  refine ⟨(2 : ℝ) ^ j * M ^ j * C, by positivity, ?_⟩
  intro i y hy
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM
  have hexp : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (mu i * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hexpBound : ∀ l ≤ j,
      |iteratedDeriv l (fun t : ℝ => Real.exp (mu i * t)) y| ≤
        M ^ j * Real.exp (mu i * y) := by
    intro l hl
    rw [iteratedDeriv_exp_const_mul]
    change |mu i ^ l * Real.exp (mu i * y)| ≤ _
    rw [abs_mul, abs_of_nonneg (pow_nonneg (hmu i) l),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (hmu i) (hmuM i) l).trans (pow_le_pow_right₀ hM hl))
      (Real.exp_pos _).le
  have hprod := IteratedLeibnizBounds.abs_iteratedDeriv_mul_le
    ((contDiff_infty.mp hexp j).contDiffAt)
    ((contDiff_infty.mp (hw i) j).contDiffAt)
    (mul_nonneg (pow_nonneg hM0 j) (Real.exp_pos _).le)
    (mul_nonneg hC.le (Real.exp_pos _).le) hexpBound
    (fun l hl => hb i y hy l hl)
  have he : Real.exp (mu i * y) * Real.exp (-(mu i + kappa) * y) =
      Real.exp (-kappa * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (2 : ℝ) ^ j * (M ^ j * Real.exp (mu i * y)) *
        (C * Real.exp (-(mu i + kappa) * y)) := hprod
    _ = ((2 : ℝ) ^ j * M ^ j * C) * Real.exp (-kappa * y) := by
      calc
        _ = ((2 : ℝ) ^ j * M ^ j * C) *
            (Real.exp (mu i * y) * Real.exp (-(mu i + kappa) * y)) := by ring
        _ = _ := by rw [he]

/-- A positive uniform leading-coefficient minimum justifies every literal
relative-remainder jet bound for the same coefficient family. -/
theorem exists_uniform_relative_jet_bound {I : Type*}
    (w : I → ℝ → ℝ) (mu A : I → ℝ) (kappa M Y amin : ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hmu : ∀ i, 0 ≤ mu i) (hmuM : ∀ i, mu i ≤ M) (hM : 1 ≤ M)
    (hamin : 0 < amin) (hA : ∀ i, amin ≤ A i)
    (hbound : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (w i) y| ≤ C * Real.exp (-(mu i + kappa) * y)) :
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |iteratedDeriv j (fun t => Real.exp (mu i * t) * w i t / A i) y| ≤
        C * Real.exp (-kappa * y) := by
  intro j
  obtain ⟨C, hC, hb⟩ := exists_uniform_weighted_product_jet_bound
    w mu kappa M Y hw hmu hmuM hM hbound j
  refine ⟨C / amin, div_pos hC hamin, ?_⟩
  intro i y hy
  rw [iteratedDeriv_div_const, abs_div, abs_of_pos (hamin.trans_le (hA i))]
  calc
    _ ≤ (C * Real.exp (-kappa * y)) / A i :=
      div_le_div_of_nonneg_right (hb i y hy) (hamin.trans_le (hA i)).le
    _ ≤ (C * Real.exp (-kappa * y)) / amin :=
      div_le_div_of_nonneg_left (mul_nonneg hC.le (Real.exp_pos _).le) hamin (hA i)
    _ = (C / amin) * Real.exp (-kappa * y) := by ring

end GiantVortex.RightTailRelativeJets

end
