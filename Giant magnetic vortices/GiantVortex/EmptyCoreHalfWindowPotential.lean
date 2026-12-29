module

public import GiantVortex.EmptyCoreHalfWindowBounds
public import GiantVortex.EmptyCoreCoefficientSecondDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform potential bounds, including both classical derivatives. -/

public section
namespace GiantVortex.EmptyCore

theorem half_window_potential_upper {N R β η : ℝ} (hN : 0 ≤ N) (hR : 2 ≤ R)
    (hβ : 0 ≤ β) (hη : 0 ≤ η) (hηR : η ≤ R / 2) (hq : N / R ^ 2 ≤ 2) :
    (N / (R - η) - N * (R - η) / R ^ 2) ^ 2 - β - 1 / (4 * (R - η) ^ 2) ≤
      1024 * (1 + η) ^ 2 := by
  obtain ⟨hg0, hg⟩ := half_window_gauge_bounds hN hR hη hηR hq
  have hs := (sq_le_sq₀ hg0 (by positivity : 0 ≤ 6 * η)).mpr hg
  have hc : 0 ≤ 1 / (4 * (R - η) ^ 2) := by positivity
  nlinarith only [hs, hc, hβ, hη, sq_nonneg η]

theorem half_window_potential_deriv_upper {N R β η : ℝ} (hN : 0 ≤ N) (hR : 2 ≤ R)
    (hη : 0 ≤ η) (hηR : η ≤ R / 2) (hq : N / R ^ 2 ≤ 2) :
    |deriv (fun t => (N / (R - t) - N * (R - t) / R ^ 2) ^ 2 - β -
      1 / (4 * (R - t) ^ 2)) η| ≤ 1024 * (1 + η) := by
  have hu : 1 ≤ R - η := by linarith only [hR, hηR]
  have hup : 0 < R - η := lt_of_lt_of_le zero_lt_one hu
  rw [(potential_hasDerivAt N R β η hup.ne').deriv]
  obtain ⟨hg0, hg⟩ := half_window_gauge_bounds hN hR hη hηR hq
  obtain ⟨hgp0, hgp⟩ := half_window_gauge_jet_bounds hN hR hηR hq
  have hprod := mul_le_mul hg hgp hgp0 (by positivity : 0 ≤ 6 * η)
  have hc0 : 0 ≤ 1 / (2 * (R - η) ^ 3) := by positivity
  have hc : 1 / (2 * (R - η) ^ 3) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (R - η) ^ 3)).mpr
    have hh := pow_le_pow_left₀ zero_le_one hu 3
    norm_num only [one_pow, one_mul] at hh ⊢
    linarith only [hh]
  apply abs_le.mpr
  have hprod0 := mul_nonneg hg0 hgp0
  constructor <;> nlinarith only [hc0, hc, hprod, hprod0, hη]

theorem half_window_potential_second_deriv_upper {N R β η : ℝ}
    (hN : 1 ≤ N) (hR : 2 ≤ R) (hηR : η ≤ R / 2) (hq : N / R ^ 2 ≤ 2) :
    |deriv (deriv (fun t => (N / (R - t) - N * (R - t) / R ^ 2) ^ 2 - β -
      1 / (4 * (R - t) ^ 2))) η| ≤ 1024 := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hRp : 0 < R := by linarith only [hR]
  have hu : 0 < R - η := by linarith only [hRp, hηR]
  rw [potential_second_deriv N R β η hRp.ne' hu.ne']
  have hcoef : 0 ≤ N ^ 2 - 1 / 4 := by nlinarith only [hN, sq_nonneg (N - 1)]
  rw [abs_of_nonneg (by positivity)]
  have huq0 : 0 ≤ N / (R - η) ^ 2 := by positivity
  have hrq0 : 0 ≤ N / R ^ 2 := by positivity
  have huq : N / (R - η) ^ 2 ≤ 10 := by
    have hh := (half_window_gauge_jet_bounds hN0 hR hηR hq).2
    linarith only [hh, hrq0]
  have hus := (sq_le_sq₀ huq0 (by norm_num : (0 : ℝ) ≤ 10)).mpr huq
  have hrs := (sq_le_sq₀ hrq0 (by norm_num : (0 : ℝ) ≤ 2)).mpr hq
  have hu2 : N ^ 2 / (R - η) ^ 4 ≤ 100 := by
    simpa only [div_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 from rfl,
      show (10 : ℝ) ^ 2 = 100 by norm_num] using hus
  have hr2 : N ^ 2 / R ^ 4 ≤ 4 := by
    simpa only [div_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 from rfl,
      show (2 : ℝ) ^ 2 = 4 by norm_num] using hrs
  have hdrop := div_le_div_of_nonneg_right
    (show 6 * (N ^ 2 - 1 / 4) ≤ 6 * N ^ 2 by linarith) (by positivity : 0 ≤ (R - η) ^ 4)
  simp only [mul_div_assoc] at hdrop ⊢
  linarith only [hdrop, hu2, hr2]

end GiantVortex.EmptyCore
end
