module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Elementary estimates at the actual fixed Weber cutoff

All quantities below are literal arithmetic expressions. The auxiliary real
parameter `b` in the first theorem is arbitrary; the second theorem substitutes
the actual coefficient `((ν - 1) / 2) * (((ν - 1) / 2) - 1)` on the exact positive
subtype occurring in the public model goal. No later increase of the cutoff is
used. These are ordinary helpers, not a proof of the model goal.
-/

public section

namespace GiantVortex.PrivateWeberModelCutoff

/-- Elementary estimates for the literal cutoff, with arbitrary real `b`.
Every denominator in the proof is positive because the cutoff is at least one.
In particular the proof never divides by `b` or assumes that `b` is nonzero. -/
theorem literal_cutoff_estimates (ν b : ℝ) (hν : 0 < ν) :
    let κ : ℝ := 1 + Real.sqrt (2 * ν) + 2 * Real.sqrt |b|
    let «λ» : ℝ := |b| / (2 * κ ^ 2)
    1 ≤ κ ∧
      0 < κ ∧
      2 * ν ≤ κ ^ 2 ∧
      4 * |b| ≤ κ ^ 2 ∧
      0 ≤ «λ» ∧
      «λ» ≤ (1 / 8 : ℝ) ∧
      «λ» < 1 ∧
      (7 / 8 : ℝ) ≤ 1 - «λ» ∧
      (8 * |b| / 7) / κ ^ 2 ≤ (2 / 7 : ℝ) ∧
      (5 / 7 : ℝ) ≤ 1 - (8 * |b| / 7) / κ ^ 2 := by
  let κ : ℝ := 1 + Real.sqrt (2 * ν) + 2 * Real.sqrt |b|
  let «λ» : ℝ := |b| / (2 * κ ^ 2)
  change 1 ≤ κ ∧
    0 < κ ∧
    2 * ν ≤ κ ^ 2 ∧
    4 * |b| ≤ κ ^ 2 ∧
    0 ≤ «λ» ∧
    «λ» ≤ (1 / 8 : ℝ) ∧
    «λ» < 1 ∧
    (7 / 8 : ℝ) ≤ 1 - «λ» ∧
    (8 * |b| / 7) / κ ^ 2 ≤ (2 / 7 : ℝ) ∧
    (5 / 7 : ℝ) ≤ 1 - (8 * |b| / 7) / κ ^ 2
  have hνsqrt : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
  have hbsqrt : 0 ≤ Real.sqrt |b| := Real.sqrt_nonneg _
  have hκone : 1 ≤ κ := by
    dsimp only [κ]
    linarith only [hνsqrt, hbsqrt]
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκone
  have hκsqpos : 0 < κ ^ 2 := sq_pos_of_pos hκpos
  have hνle : Real.sqrt (2 * ν) ≤ κ := by
    dsimp only [κ]
    linarith only [hbsqrt]
  have hble : 2 * Real.sqrt |b| ≤ κ := by
    dsimp only [κ]
    linarith only [hνsqrt]
  have hνsq : 2 * ν ≤ κ ^ 2 := by
    calc
      2 * ν = Real.sqrt (2 * ν) ^ 2 :=
        (Real.sq_sqrt (mul_nonneg (by norm_num) hν.le)).symm
      _ ≤ κ ^ 2 := (sq_le_sq₀ hνsqrt hκpos.le).2 hνle
  have hbsq : 4 * |b| ≤ κ ^ 2 := by
    calc
      4 * |b| = (2 * Real.sqrt |b|) ^ 2 := by
        norm_num [mul_pow, Real.sq_sqrt (abs_nonneg b)]
      _ ≤ κ ^ 2 :=
        (sq_le_sq₀ (mul_nonneg (by norm_num) hbsqrt) hκpos.le).2 hble
  have hLambdaNonneg : 0 ≤ «λ» :=
    div_nonneg (abs_nonneg b) (mul_nonneg (by norm_num) hκsqpos.le)
  have hLambdaLe : «λ» ≤ (1 / 8 : ℝ) := by
    change |b| / (2 * κ ^ 2) ≤ (1 / 8 : ℝ)
    apply (div_le_iff₀ (mul_pos (by norm_num) hκsqpos)).2
    linarith only [hbsq]
  have hLambdaLt : «λ» < 1 := lt_of_le_of_lt hLambdaLe (by norm_num)
  have hgap : (7 / 8 : ℝ) ≤ 1 - «λ» := by
    linarith only [hLambdaLe]
  have htail : (8 * |b| / 7) / κ ^ 2 ≤ (2 / 7 : ℝ) := by
    apply (div_le_iff₀ hκsqpos).2
    linarith only [hbsq]
  have hpositive : (5 / 7 : ℝ) ≤ 1 - (8 * |b| / 7) / κ ^ 2 := by
    linarith only [htail]
  exact ⟨hκone, hκpos, hνsq, hbsq, hLambdaNonneg, hLambdaLe, hLambdaLt, hgap,
    htail, hpositive⟩

/-- The same estimates with the exact positive subtype, exponent, coefficient,
and fixed cutoff of the public Weber model goal. -/
theorem model_cutoff_estimates (ν : Set.Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let b : ℝ := a * (a - 1)
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |b|
    let «λ» : ℝ := |b| / (2 * κ ^ 2)
    1 ≤ κ ∧
      0 < κ ∧
      2 * (ν : ℝ) ≤ κ ^ 2 ∧
      4 * |b| ≤ κ ^ 2 ∧
      0 ≤ «λ» ∧
      «λ» ≤ (1 / 8 : ℝ) ∧
      «λ» < 1 ∧
      (7 / 8 : ℝ) ≤ 1 - «λ» ∧
      (8 * |b| / 7) / κ ^ 2 ≤ (2 / 7 : ℝ) ∧
      (5 / 7 : ℝ) ≤ 1 - (8 * |b| / 7) / κ ^ 2 := by
  exact literal_cutoff_estimates (ν : ℝ)
    ((((ν : ℝ) - 1) / 2) * ((((ν : ℝ) - 1) / 2) - 1)) ν.property

end GiantVortex.PrivateWeberModelCutoff

end
