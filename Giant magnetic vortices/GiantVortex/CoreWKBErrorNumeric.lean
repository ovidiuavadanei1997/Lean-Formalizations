module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical rules for the value and normalized first derivative of the core
Weber correction. All derivatives here are explicit numerical jet inputs. -/

public section
namespace GiantVortex.CoreWKB

theorem sqrt_sub_one_le {z : ℝ} (hz : 0 ≤ z) :
    |Real.sqrt z - 1| ≤ |z - 1| := by
  have hfac : |Real.sqrt z - 1| * (Real.sqrt z + 1) = |z - 1| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt z + 1), ← abs_mul]
    congr 1
    nlinarith only [Real.sq_sqrt hz]
  nlinarith only [hfac, mul_nonneg (abs_nonneg (Real.sqrt z - 1)) (Real.sqrt_nonneg z)]

/-- Product rule with a common positive derivative weight. -/
theorem product_jet_bound {p f g fp gp a b K : ℝ}
    (hp : 0 < p) (hK : 1 ≤ K) (hf : |f| ≤ K) (hg : |g| ≤ 3)
    (he : |f - 1| + |fp| / p ≤ a) (hj : |g - 1| + |gp| / p ≤ b) :
    |f * g - 1| + |fp * g + f * gp| / p ≤ 3 * a + K * b := by
  have hv : |f * g - 1| ≤ 3 * |f - 1| + K * |g - 1| := by
    calc
      _ = |(f - 1) * g + (g - 1)| := congrArg abs (by ring)
      _ ≤ |f - 1| * |g| + |g - 1| := by simpa only [abs_mul] using abs_add_le ((f - 1) * g) (g - 1)
      _ ≤ |f - 1| * 3 + K * |g - 1| := add_le_add
        (mul_le_mul_of_nonneg_left hg (abs_nonneg _))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (abs_nonneg (g - 1)))
      _ = _ := by ring
  have hd : |fp * g + f * gp| ≤ 3 * |fp| + K * |gp| := by
    calc
      _ ≤ |fp| * |g| + |f| * |gp| := by simpa only [abs_mul] using abs_add_le (fp * g) (f * gp)
      _ ≤ |fp| * 3 + K * |gp| := add_le_add
        (mul_le_mul_of_nonneg_left hg (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hf (abs_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ 3 * |f - 1| + K * |g - 1| + (3 * |fp| + K * |gp|) / p :=
      add_le_add hv (div_le_div_of_nonneg_right hd hp.le)
    _ = 3 * (|f - 1| + |fp| / p) + K * (|g - 1| + |gp| / p) := by ring
    _ ≤ 3 * a + K * b := add_le_add
      (mul_le_mul_of_nonneg_left he (by norm_num))
      (mul_le_mul_of_nonneg_left hj (by linarith only [hK]))

/-- Exponentiating a small action error preserves its normalized first-jet
bound. No derivative is taken of an asymptotic estimate. -/
theorem exponential_jet_bound {p e ep a : ℝ}
    (hp : 0 < p) (he : |e| ≤ 1) (hj : |e| + |ep| / p ≤ a) :
    |Real.exp (-e)| ≤ 3 ∧
      |Real.exp (-e) - 1| + |(-ep) * Real.exp (-e)| / p ≤ 3 * a := by
  have hv : |Real.exp (-e) - 1| ≤ 2 * |e| := by
    simpa only [abs_neg] using Real.abs_exp_sub_one_le (by simpa only [abs_neg] using he : |-e| ≤ 1)
  have hf : |Real.exp (-e)| ≤ 3 := by
    rw [abs_of_pos (Real.exp_pos _)]
    linarith only [le_abs_self (Real.exp (-e) - 1), hv, he]
  refine ⟨hf, ?_⟩
  have hd : |(-ep) * Real.exp (-e)| ≤ 3 * |ep| := by
    rw [abs_mul, abs_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
  calc
    _ ≤ 2 * |e| + (3 * |ep|) / p := add_le_add hv (div_le_div_of_nonneg_right hd hp.le)
    _ ≤ 3 * (|e| + |ep| / p) := by
      simp only [mul_div_assoc]
      nlinarith only [abs_nonneg e]
    _ ≤ 3 * a := mul_le_mul_of_nonneg_left hj (by norm_num)

end GiantVortex.CoreWKB
end
