module

public import GiantVortex.GaussianIntervalGapMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The extra endpoint gap and differentiated multiplier in the manuscript's
scalar conjugation are absorbed by the unused Gaussian decay. -/

public section
namespace GiantVortex.ScalarConjugationKernelBounds

theorem gap_gaussian_absorb {c x s : ℝ} (hc : 0 < c) (hx : 1 ≤ x) (hs : 1 ≤ s) :
    |x - s| * Real.exp (-(4 * c) * |x ^ 2 - s ^ 2|) ≤
      (1 / (2 * c)) * Real.exp (-(2 * c) * |x ^ 2 - s ^ 2|) := by
  have hgap : 1 * |x - s| ≤ |x ^ 2 - s ^ 2| := by
    rw [show x ^ 2 - s ^ 2 = (x + s) * (x - s) from by ring,
      abs_mul, abs_of_nonneg (by linarith only [hx, hs] : 0 ≤ x + s)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx, hs]) (abs_nonneg _)
  have h := GaussianInterval.gap_pow_gaussian_absorb
    (by positivity : 0 < 4 * c) (by norm_num : (0 : ℝ) < 1) (abs_nonneg (x-s)) hgap 1
  simpa only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul, mul_one,
    show (4 * c) / 2 = 2 * c from by ring,
    show 2 / (4 * c) = 1 / (2 * c) from by field_simp; norm_num] using h

theorem weaken_envelope {c C x s g : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hx : 1 ≤ x) (hs : 1 ≤ s)
    (hg : |g| ≤ C / (1 + min x s) * Real.exp (-(4 * c) * |x ^ 2 - s ^ 2|)) :
    |g| ≤ C / (1 + min x s) * Real.exp (-2 * c * |x ^ 2 - s ^ 2|) :=
  hg.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hc.le (abs_nonneg (x ^ 2-s ^ 2))]))
    (div_nonneg hC (by linarith only [le_min hx hs] : 0 ≤ 1 + min x s)))

theorem constant_product_envelope {c C A x s g a : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hx : 1 ≤ x) (hs : 1 ≤ s)
    (ha : |a| ≤ A)
    (hg : |g| ≤ C / (1 + min x s) * Real.exp (-(4 * c) * |x ^ 2 - s ^ 2|)) :
    |a * g| ≤ (A * C) / (1 + min x s) * Real.exp (-2 * c * |x ^ 2 - s ^ 2|) :=
  (abs_mul a g).trans_le ((mul_le_mul ha (weaken_envelope hc hC hx hs hg)
    (abs_nonneg _) hA).trans_eq (by ring))

theorem gap_product_envelope {c C R x s g a : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (hR : 0 < R) (hx : 1 ≤ x) (hs : 1 ≤ s)
    (ha : |a| ≤ 2 * |x - s| / R)
    (hg : |g| ≤ C / (1 + min x s) * Real.exp (-(4 * c) * |x ^ 2 - s ^ 2|)) :
    |a * g| ≤ (C / (c * R)) / (1 + min x s) * Real.exp (-2 * c * |x ^ 2 - s ^ 2|) :=
  have hb : 0 < 1 + min x s := by linarith only [le_min hx hs]
  have hbase := mul_le_mul ha hg (abs_nonneg g) (by positivity : 0 ≤ 2 * |x-s| / R)
  have heq : (2 * |x-s| / R) * (C / (1 + min x s) * Real.exp (-(4*c)*|x^2-s^2|)) =
      (2*C / (R*(1+min x s))) * (|x-s| * Real.exp (-(4*c)*|x^2-s^2|)) := by
    simp only [div_eq_mul_inv, mul_inv, neg_mul]
    ring
  have hm := mul_le_mul_of_nonneg_left (gap_gaussian_absorb hc hx hs)
    (by positivity : 0 ≤ 2*C / (R*(1+min x s)))
  have hcst : (2*C / (R*(1+min x s))) *
      ((1/(2*c)) * Real.exp (-(2*c)*|x^2-s^2|)) =
      (C/(c*R))/(1+min x s)*Real.exp (-2*c*|x^2-s^2|) := by
    simp only [div_eq_mul_inv, mul_inv, neg_mul]
    ring
  (abs_mul a g).trans_le (hbase.trans (heq.trans_le (hm.trans_eq hcst)))

theorem conjugated_envelopes {c C R x s g j q qd : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (hR : 1 ≤ R) (hx : 1 ≤ x) (hs : 1 ≤ s)
    (hq : |q| ≤ 2) (hqe : |q - 1| ≤ 2 * |x-s| / R) (hqd : |qd| ≤ 2 / R)
    (hg : |g| ≤ C / (1 + min x s) * Real.exp (-(4*c)*|x^2-s^2|))
    (hj : |j| ≤ C / (1 + min x s) * Real.exp (-(4*c)*|x^2-s^2|)) :
    |q*g| ≤ (4*C)/(1+min x s)*Real.exp (-2*c*|x^2-s^2|) ∧
    |qd*g+q*j| ≤ (4*C)/(1+min x s)*Real.exp (-2*c*|x^2-s^2|) ∧
    |(q-1)*g| ≤ ((C/c+2*C)/R)/(1+min x s)*Real.exp (-2*c*|x^2-s^2|) ∧
    |qd*g+(q-1)*j| ≤ ((C/c+2*C)/R)/(1+min x s)*Real.exp (-2*c*|x^2-s^2|) :=
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hb : 0 < 1+min x s := by linarith only [le_min hx hs]
  have hqd2 : |qd| ≤ 2 := hqd.trans ((div_le_iff₀ hRp).mpr (by linarith only [hR]))
  have hbaseg := constant_product_envelope hc hC (by norm_num : (0 : ℝ) ≤ 2) hx hs hq hg
  have hbasej := constant_product_envelope hc hC (by norm_num : (0 : ℝ) ≤ 2) hx hs hq hj
  have hbased := constant_product_envelope hc hC (by norm_num : (0 : ℝ) ≤ 2) hx hs hqd2 hg
  have herrorg := gap_product_envelope hc hC hRp hx hs hqe hg
  have herrorj := gap_product_envelope hc hC hRp hx hs hqe hj
  have herrord := constant_product_envelope hc hC (by positivity : 0 ≤ 2/R) hx hs hqd hg
  have hconstant : C/(c*R) ≤ (C/c+2*C)/R := by
    simpa only [div_mul_eq_div_div] using
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 2*C)) hRp.le
  ⟨hbaseg.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith only [hC] : 2*C ≤ 4*C) hb.le) (Real.exp_nonneg _)),
    (abs_add_le (qd*g) (q*j)).trans ((add_le_add hbased hbasej).trans_eq (by ring)),
    herrorg.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hconstant hb.le)
      (Real.exp_nonneg _)),
    (abs_add_le (qd*g) ((q-1)*j)).trans ((add_le_add herrord herrorj).trans_eq (by
      simp only [div_eq_mul_inv, mul_inv]
      ring))⟩

end GiantVortex.ScalarConjugationKernelBounds
end
