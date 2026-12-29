module

public import GiantVortex.NormalizedScalarRatio
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial integral and exponential estimates for the normalized ratio. -/

public section
open Set MeasureTheory
namespace GiantVortex

theorem integral_quadratic_error_le {Δ : ℝ → ℝ} {K η A R : ℝ}
    (hK : 0 ≤ K) (hKη : K ≤ η) (hA : 0 ≤ A) (hR : 0 < R)
    (hc : ContinuousOn Δ (Icc K η))
    (hb : ∀ t ∈ Icc K η, |Δ t| ≤ A / R * (1 + t) ^ 2) :
    |∫ t in K..η, Δ t| ≤ A / R * (1 + η) ^ 3 := by
  have hη : 0 ≤ η := hK.trans hKη
  have hbound : ∀ t ∈ Icc K η, |Δ t| ≤ A / R * (1 + η) ^ 2 := by
    intro t ht
    exact (hb t ht).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [hK, ht.1]) (by linarith only [ht.2]) 2)
      (div_nonneg hA hR.le))
  have hi := intervalIntegral.integral_mono_on (μ := volume) hKη
    (hc.abs.intervalIntegrable_of_Icc hKη)
    (continuousOn_const.intervalIntegrable_of_Icc hKη) hbound
  have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := Δ) hKη
  have hh := hnorm.trans hi
  rw [intervalIntegral.integral_const] at hh
  simp only [smul_eq_mul] at hh
  calc
    _ ≤ (η - K) * (A / R * (1 + η) ^ 2) := hh
    _ ≤ (1 + η) * (A / R * (1 + η) ^ 2) := mul_le_mul_of_nonneg_right
      (by linarith only [hK]) (by positivity)
    _ = _ := by ring

theorem normalized_value_error_le {f g I Z G : ℝ}
    (hg : 0 < g) (hgG : g ≤ G) (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1)
    (hratio : f / g = Real.exp (-I)) (hI : |I| ≤ Z) :
    |f - g| ≤ 2 * Z * G := by
  have hid : f - g = (Real.exp (-I) - 1) * g := by
    have hh := (div_eq_iff hg.ne').mp hratio
    rw [hh]
    ring
  rw [hid, abs_mul, abs_of_pos hg]
  have hsmall : |-I| ≤ 1 := by rw [abs_neg]; exact hI.trans hZ1
  have he := Real.abs_exp_sub_one_le hsmall
  rw [abs_neg] at he
  exact mul_le_mul ((he.trans (mul_le_mul_of_nonneg_left hI (by norm_num)))) hgG
    hg.le (mul_nonneg (by norm_num) hZ)

end GiantVortex
end
