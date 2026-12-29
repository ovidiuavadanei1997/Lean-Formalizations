module

public import GiantVortex.EmptyCoreDefectPolynomialBounds
public import GiantVortex.EmptyCoreHalfWindowBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First-derivative error relative to the Weber coefficient. -/

public section
namespace GiantVortex.EmptyCore

theorem potential_weber_defect_deriv_bound {N R b A η : ℝ}
    (hN : 0 ≤ N) (hR : 2 ≤ R) (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hA : 0 ≤ A) (hη : 0 ≤ η) (hηR : η ≤ R / 2)
    (hq : N / R ^ 2 ≤ 2) (hb : |2 * N / R ^ 2 - b| ≤ A / R) :
    |deriv (fun t => ((N / (R - t) - N * (R - t) / R ^ 2) ^ 2 - b ^ 2 -
      1 / (4 * (R - t) ^ 2)) - (b ^ 2 * t ^ 2 - b ^ 2)) η| ≤
      (24 * A + 145) * (1 + η) ^ 2 / R := by
  have hRp : 0 < R := by linarith only [hR]
  have hu : 1 ≤ R - η := by linarith only [hR, hηR]
  have hup : 0 < R - η := lt_of_lt_of_le zero_lt_one hu
  have hP := gauge_affine_defect_polynomial_bound hN hRp hA hη hηR hq hb
  have hQ := gauge_jet_affine_defect_polynomial_bound hN hRp hA hη hηR hq hb
  obtain ⟨hgp0, hgp⟩ := half_window_gauge_jet_bounds hN hR hηR hq
  have hc : 1 / (2 * (R - η) ^ 3) ≤ 1 / R := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * (R - η) ^ 3) hRp).mpr
    have hs := pow_le_pow_left₀ zero_le_one hu 2
    have hh := mul_le_mul_of_nonneg_right hs hup.le
    norm_num only [one_pow, one_mul] at hh
    nlinarith only [hh, hηR]
  have hfirst : |2 * (N / (R - η) - N * (R - η) / R ^ 2 - b * η) *
      (N / (R - η) ^ 2 + N / R ^ 2)| ≤ 20 * (A + 4) * (1 + η) ^ 2 / R := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_of_nonneg hgp0]
    have hh := mul_le_mul hP hgp hgp0
      (show 0 ≤ (A + 4) * (1 + η) ^ 2 / R by positivity)
    have hh' := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 2 by norm_num)
    convert hh' using 1 <;> ring
  have hsecond : |2 * b * η * (N / (R - η) ^ 2 + N / R ^ 2 - b)| ≤
      4 * (A + 16) * (1 + η) ^ 2 / R := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * b * η by positivity)]
    have hbη : 2 * b * η ≤ 4 * (1 + η) := by
      nlinarith only [mul_le_mul_of_nonneg_right hb2 hη]
    have hh := mul_le_mul hbη hQ (abs_nonneg _)
      (show 0 ≤ 4 * (1 + η) by positivity)
    convert hh using 1
    ring
  rw [(potential_weber_defect_hasDerivAt N R b η hup.ne').deriv]
  have hc0 : 0 ≤ 1 / (2 * (R - η) ^ 3) := by positivity
  have ht := (abs_add_le
    (2 * (N / (R - η) - N * (R - η) / R ^ 2 - b * η) * (N / (R - η) ^ 2 + N / R ^ 2))
    (2 * b * η * (N / (R - η) ^ 2 + N / R ^ 2 - b)))
  have hd := abs_sub_le
    (2 * (N / (R - η) - N * (R - η) / R ^ 2 - b * η) * (N / (R - η) ^ 2 + N / R ^ 2) +
      2 * b * η * (N / (R - η) ^ 2 + N / R ^ 2 - b)) 0 (1 / (2 * (R - η) ^ 3))
  simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hc0] at hd
  apply (hd.trans (add_le_add (ht.trans (add_le_add hfirst hsecond)) hc)).trans
  have heq : 20 * (A + 4) * (1 + η) ^ 2 / R +
      4 * (A + 16) * (1 + η) ^ 2 / R + 1 / R =
      ((24 * A + 144) * (1 + η) ^ 2 + 1) / R := by ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ hRp.le
  have hs : 1 ≤ (1 + η) ^ 2 := by nlinarith only [hη, sq_nonneg η]
  nlinarith only [hs]

end GiantVortex.EmptyCore
end
