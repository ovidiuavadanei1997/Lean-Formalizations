module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace GiantVortex.MainExpansion

private theorem leading_identities {n b L : ℝ} (hb : 0 < b)
    (hL : L ^ 2 = 2 * n / Real.sqrt b) :
    n ^ 2 = b / 4 * L ^ 4 ∧ Real.sqrt b * n = b / 2 * L ^ 2 := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have h : Real.sqrt b * L ^ 2 = 2 * n := by
    rw [hL, mul_div_cancel₀ _ hs.ne']
  constructor
  · have hh := congrArg (fun z : ℝ => z ^ 2) h
    simp only [mul_pow, Real.sq_sqrt hb.le] at hh
    linarith only [hh]
  · have hh := congrArg (fun z : ℝ => z * Real.sqrt b) h
    calc
      _ = Real.sqrt b ^ 2 * L ^ 2 / 2 := by linarith only [hh]
      _ = _ := by rw [Real.sq_sqrt hb.le]; ring

private theorem first_remainder {n b s R L : ℝ} (hR : 0 < R)
    (h : n ^ 2 = b / 4 * L ^ 4) :
    R * (s + 2 * b * (R - L)) =
      R * (-2 * n ^ 2 / R ^ 3 + b / 2 * R + s) +
        b / 2 * (R - L) ^ 2 * ((L / R) ^ 2 + 2 * (L / R) + 3) := by
  rw [h]
  field_simp
  ring

private theorem bulk_remainder {n b R L : ℝ} (hR : 0 < R)
    (h : n ^ 2 = b / 4 * L ^ 4) (he : Real.sqrt b * n = b / 2 * L ^ 2) :
    n ^ 2 / R ^ 2 + b / 4 * R ^ 2 =
      Real.sqrt b * n + b / 4 * (R - L) ^ 2 * (1 + L / R) ^ 2 := by
  rw [h, he]
  field_simp
  ring

private theorem quadratic_bounds {b D μ x : ℝ} (hb : 0 < b) (hb4 : b ≤ 4)
    (hd : |μ| ≤ D) (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    |b / 2 * μ ^ 2 * (x ^ 2 + 2 * x + 3)| ≤ 22 * D ^ 2 ∧
    |b / 4 * μ ^ 2 * (1 + x) ^ 2| ≤ 9 * D ^ 2 := by
  have hd2 : μ ^ 2 ≤ D ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg μ) hd 2
  have hxq := pow_le_pow_left₀ hx hx2 2
  constructor
  · rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2 * D ^ 2 * 11 := by
        exact mul_le_mul (mul_le_mul (by linarith only [hb4]) hd2 (sq_nonneg _)
          (by norm_num)) (by linarith only [hxq, hx2]) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ 1 * D ^ 2 * 9 := by
        exact mul_le_mul (mul_le_mul (by linarith only [hb4]) hd2 (sq_nonneg _)
          (by norm_num)) (by linarith only [hxq, hx2]) (by positivity) (by positivity)
      _ = _ := by ring

/-- Bounded remainders after scaling the first variation and expanding the energy. -/
theorem reduced_taylor {n b L R s D S E T : ℝ} (hb : 0 < b) (hb4 : b ≤ 4)
    (hL : L ^ 2 = 2 * n / Real.sqrt b) (hL0 : 0 < L)
    (hR : 0 < R) (hD : D ≤ R) (hd : |R - L| ≤ D) (hs : |s| ≤ S)
    (hv : |R * (-2 * n ^ 2 / R ^ 3 + b / 2 * R + s)| ≤ E)
    (he : |T - (n ^ 2 / R ^ 2 + b / 4 * R ^ 2 + s * R)| ≤ E) :
    |R * (s + 2 * b * (R - L))| ≤ E + 22 * D ^ 2 ∧
    |T - (Real.sqrt b * n + s * L)| ≤ E + 9 * D ^ 2 + S * D := by
  have h2 : L / R ≤ 2 := (div_le_iff₀ hR).mpr (by linarith only [hD, (abs_le.mp hd).1])
  obtain ⟨h, heq⟩ := leading_identities hb hL
  obtain ⟨hvar, hbulk⟩ := quadratic_bounds hb hb4 hd (div_pos hL0 hR).le h2
  constructor
  · rw [first_remainder hR h]
    exact (abs_add_le _ _).trans (add_le_add hv hvar)
  · have hprod : |s * (R - L)| ≤ S * D := by
      rw [abs_mul]
      exact mul_le_mul hs hd (abs_nonneg _) ((abs_nonneg s).trans hs)
    have hbase := bulk_remainder hR h heq
    have hdiff : T - (Real.sqrt b * n + s * L) =
        (T - (n ^ 2 / R ^ 2 + b / 4 * R ^ 2 + s * R)) +
          b / 4 * (R - L) ^ 2 * (1 + L / R) ^ 2 + s * (R - L) := by
      rw [hbase]
      ring
    rw [hdiff]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add he hbulk)) hprod)

end GiantVortex.MainExpansion
end
