module

public import GiantVortex.NonlinearLeftPolynomialBounds
import Mathlib.Tactic.FieldSimp

/-! Restoring the radial square-root factor preserves the full homogeneous
jet comparison, with one cubic polynomial loss in value and one extra power
for the unscaled derivative. -/

public section
namespace GiantVortex.NonlinearLeft

theorem langer_homogeneous_difference_bound {f fp g gp Q Qp b E A B R : ℝ}
    (hb : 1 ≤ b) (hE : 0 ≤ E) (_hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R)
    (hQ : |Q| ≤ 2) (hQ1 : |Q-1| ≤ 2*b/R) (hQp : |Qp| ≤ 2/R)
    (hf : |f| ≤ E) (hg : |g| ≤ E) (hgp : |gp| ≤ B*b*E)
    (hfg : |f-g| ≤ A/R*b^3*E) (hfgp : |fp-gp| ≤ A/R*b^4*E) :
    |Q*f-g| ≤ (2*A+2*B+4)/R*b^3*E ∧
      |Qp*f+Q*fp-gp| ≤ (2*A+2*B+4)/R*b^4*E := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hEdiv : 0 ≤ E/R := div_nonneg hE hR.le
  have hb3 : b ≤ b^3 := by nlinarith only [hb,sq_nonneg (b-1),mul_nonneg hb0 (sq_nonneg (b-1))]
  have hb4 : b^2 ≤ b^4 := by
    have hh : 1 ≤ b^2 := one_le_pow₀ hb
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg b)]
  have h14 : 1 ≤ b^4 := one_le_pow₀ hb
  have hv0 : |Q*f-g| ≤ 2*(A/R*b^3*E)+(2*b/R)*E := by
    have he : Q*f-g = Q*(f-g)+(Q-1)*g := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hQ hfg (abs_nonneg _) (by norm_num))
        (mul_le_mul hQ1 hg (abs_nonneg _) (by positivity)))
  have hj0 : |Qp*f+Q*fp-gp| ≤
      2*(A/R*b^4*E)+(2*b/R)*(B*b*E)+(2/R)*E := by
    have he : Qp*f+Q*fp-gp = (Q*(fp-gp)+(Q-1)*gp)+Qp*f := by ring
    rw [he]
    have ht := (abs_add_le (Q*(fp-gp)+(Q-1)*gp) (Qp*f)).trans
      (add_le_add (abs_add_le (Q*(fp-gp)) ((Q-1)*gp)) (le_refl |Qp*f|))
    simp only [abs_mul] at ht
    exact ht.trans (add_le_add
      (add_le_add (mul_le_mul hQ hfgp (abs_nonneg _) (by norm_num))
        (mul_le_mul hQ1 hgp (abs_nonneg _) (by positivity)))
      (mul_le_mul hQp hf (abs_nonneg _) (by positivity)))
  constructor
  · apply hv0.trans
    have hp := mul_le_mul_of_nonneg_right hb3 hEdiv
    have hBE : 0 ≤ B*b^3*(E/R) := by positivity
    have hpos := mul_nonneg (pow_nonneg hb0 3) hEdiv
    simp only [div_eq_mul_inv] at hp hBE hpos ⊢
    nlinarith only [hp,hBE,hpos]
  · apply hj0.trans
    have hp := mul_le_mul_of_nonneg_right hb4 (mul_nonneg hB hEdiv)
    have hp1 := mul_le_mul_of_nonneg_right h14 hEdiv
    have hpos := mul_nonneg (pow_nonneg hb0 4) hEdiv
    simp only [div_eq_mul_inv] at hp hp1 hpos ⊢
    nlinarith only [hp,hp1,hpos]

end GiantVortex.NonlinearLeft
end
