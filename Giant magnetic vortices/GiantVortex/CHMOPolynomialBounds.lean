module

public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial bounds for the CHMO contraction map

These estimates hold in every normed commutative ring, in particular the
bounded-continuous-function algebra used in the CHMO left-germ construction.
They prove the actual monomial difference estimates directly from norm bounds;
no Lipschitz assumption on an unconstructed nonlinear map is used.

The real bounds `M` and `D` need no separate sign hypotheses: the displayed
norm bounds already imply their nonnegativity. Product estimates retain only
the component norm bounds that their factorizations actually require.
-/

public section

namespace GiantVortex.CHMOPolynomial

variable {E : Type*} [NormedCommRing E]
variable {a b c d : E} {M D : ℝ}

private theorem square_norm_le (ha : ‖a‖ ≤ M) : ‖a ^ 2‖ ≤ M ^ 2 := by
  simpa only [pow_two] using norm_mul_le_of_le ha ha

/-- The square monomial has difference bound `2 M D` on a norm ball. -/
theorem square_difference_le (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hab : ‖a - b‖ ≤ D) : ‖a ^ 2 - b ^ 2‖ ≤ 2 * M * D := by
  calc
    ‖a ^ 2 - b ^ 2‖ = ‖(a + b) * (a - b)‖ := by congr 1; ring
    _ ≤ (M + M) * D := norm_mul_le_of_le (norm_add_le_of_le ha hb) hab
    _ = 2 * M * D := by ring

/-- The cube monomial has difference bound `3 M² D` on a norm ball. -/
theorem cube_difference_le (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hab : ‖a - b‖ ≤ D) : ‖a ^ 3 - b ^ 3‖ ≤ 3 * M ^ 2 * D := by
  have ha₂ : ‖a ^ 2‖ ≤ M ^ 2 := square_norm_le ha
  have hb₂ : ‖b ^ 2‖ ≤ M ^ 2 := square_norm_le hb
  have habmul : ‖a * b‖ ≤ M ^ 2 := by
    simpa only [pow_two] using norm_mul_le_of_le ha hb
  have hfactor : ‖a ^ 2 + a * b + b ^ 2‖ ≤ 3 * M ^ 2 := by
    calc
      ‖a ^ 2 + a * b + b ^ 2‖ ≤ (M ^ 2 + M ^ 2) + M ^ 2 :=
        norm_add_le_of_le (norm_add_le_of_le ha₂ habmul) hb₂
      _ = 3 * M ^ 2 := by ring
  calc
    ‖a ^ 3 - b ^ 3‖ = ‖(a ^ 2 + a * b + b ^ 2) * (a - b)‖ := by
      congr 1
      ring
    _ ≤ (3 * M ^ 2) * D := norm_mul_le_of_le hfactor hab

/-- The two-variable product has difference bound `2 M D`.
Only the first old component and the second new component need a norm bound. -/
theorem product_difference_le (ha : ‖a‖ ≤ M) (hd : ‖d‖ ≤ M)
    (hac : ‖a - c‖ ≤ D) (hbd : ‖b - d‖ ≤ D) :
    ‖a * b - c * d‖ ≤ 2 * M * D := by
  calc
    ‖a * b - c * d‖ = ‖a * (b - d) + (a - c) * d‖ := by congr 1; ring
    _ ≤ M * D + D * M :=
      norm_add_le_of_le (norm_mul_le_of_le ha hbd) (norm_mul_le_of_le hac hd)
    _ = 2 * M * D := by ring

/-- The `a b²` monomial has difference bound `3 M² D` on a product norm ball.
The unused norm bound on `c` is omitted from this stronger formulation. -/
theorem mul_square_difference_le (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hd : ‖d‖ ≤ M)
    (hac : ‖a - c‖ ≤ D) (hbd : ‖b - d‖ ≤ D) :
    ‖a * b ^ 2 - c * d ^ 2‖ ≤ 3 * M ^ 2 * D := by
  have hsq : ‖b ^ 2 - d ^ 2‖ ≤ 2 * M * D := square_difference_le hb hd hbd
  have hd₂ : ‖d ^ 2‖ ≤ M ^ 2 := square_norm_le hd
  calc
    ‖a * b ^ 2 - c * d ^ 2‖ = ‖a * (b ^ 2 - d ^ 2) + (a - c) * d ^ 2‖ := by
      congr 1
      ring
    _ ≤ M * (2 * M * D) + D * M ^ 2 :=
      norm_add_le_of_le (norm_mul_le_of_le ha hsq) (norm_mul_le_of_le hac hd₂)
    _ = 3 * M ^ 2 * D := by ring

/-- The `a² b` variant of the mixed cubic difference bound. -/
theorem square_mul_difference_le (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M)
    (hac : ‖a - c‖ ≤ D) (hbd : ‖b - d‖ ≤ D) :
    ‖a ^ 2 * b - c ^ 2 * d‖ ≤ 3 * M ^ 2 * D := by
  calc
    ‖a ^ 2 * b - c ^ 2 * d‖ = ‖b * a ^ 2 - d * c ^ 2‖ := by
      rw [mul_comm (a ^ 2) b, mul_comm (c ^ 2) d]
    _ ≤ 3 * M ^ 2 * D := mul_square_difference_le hb ha hc hbd hac

end GiantVortex.CHMOPolynomial

end
