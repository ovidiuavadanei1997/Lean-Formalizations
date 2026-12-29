module

public import GiantVortex.CoreWKBModelAction
public import GiantVortex.RadialFiniteWeberInverseIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating the true-overlap symbol error on a finite positive interval. -/

public section
open Set MeasureTheory
namespace GiantVortex.CoreWKB

/-- An inverse-cube error has an integrable, cutoff-uniform contribution. -/
theorem integral_error_bound {L η C E : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hLη : L ≤ η) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc L η))
    (herr : ∀ s ∈ Icc L η, |f s| ≤ C / s ^ 3 + E) :
    |∫ s in L..η, f s| ≤ C / (2 * L ^ 2) + (η - L) * E := by
  have hg : ContinuousOn (fun s : ℝ => C / s ^ 3) (Icc L η) :=
    continuousOn_const.div (continuousOn_id.pow 3)
      (fun s hs => (pow_pos (hL.trans_le hs.1) 3).ne')
  calc
    |∫ s in L..η, f s| ≤ ∫ s in L..η, |f s| :=
      intervalIntegral.abs_integral_le_integral_abs hLη
    _ ≤ ∫ s in L..η, (C / s ^ 3 + E) :=
      intervalIntegral.integral_mono_on hLη
        (hf.abs.intervalIntegrable_of_Icc hLη)
        ((hg.add continuousOn_const).intervalIntegrable_of_Icc hLη) herr
    _ = (∫ s in L..η, C / s ^ 3) + (η - L) * E := by
      rw [intervalIntegral.integral_add (hg.intervalIntegrable_of_Icc hLη)
        intervalIntegrable_const, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
    _ ≤ C / (2 * L ^ 2) + (η - L) * E :=
      add_le_add
        (RadialFiniteWeber.integral_le_inverse_cube hL hLη hC hg (fun _ _ => le_rfl)) le_rfl

/-- The sharp pointwise symbol expansion gives the manuscript's integrated
quadratic-logarithmic action error. -/
theorem action_error_bound {L η C R b β : ℝ} {p : ℝ → ℝ}
    (hL : 0 < L) (hLη : L ≤ η) (hC : 0 ≤ C) (hR : 0 < R) (hb : 0 < b)
    (hp : ContinuousOn p (Icc L η))
    (herr : ∀ s ∈ Icc L η,
      |p s - (b * s - β / (2 * b * s))| ≤ C * (1 / s ^ 3 + s ^ 2 / R)) :
    |FiniteWeber.action p L η -
      (b / 2 * (η ^ 2 - L ^ 2) - β / (2 * b) * Real.log (η / L))| ≤
      C / L ^ 2 + C * η ^ 3 / R := by
  have hη : 0 < η := hL.trans_le hLη
  have hm : ContinuousOn (fun s : ℝ => b * s - β / (2 * b * s)) (Icc L η) :=
    (continuousOn_const.mul continuousOn_id).sub
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun s hs => mul_ne_zero (mul_ne_zero (by norm_num) hb.ne')
          (hL.trans_le hs.1).ne'))
  have hi := integral_error_bound hL hLη hC (hp.sub hm)
    (E := C * η ^ 2 / R) (fun s hs => calc
      |p s - (b * s - β / (2 * b * s))| ≤ C * (1 / s ^ 3 + s ^ 2 / R) := herr s hs
      _ ≤ C / s ^ 3 + C * η ^ 2 / R := by
        have hs2 : s ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (hL.trans_le hs.1).le hs.2 2
        have hsc := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs2 hR.le) hC
        calc
          C * (1 / s ^ 3 + s ^ 2 / R) = C / s ^ 3 + C * (s ^ 2 / R) := by ring
          _ ≤ C / s ^ 3 + C * η ^ 2 / R := by
            simpa only [mul_div_assoc] using add_le_add (le_refl (C / s ^ 3)) hsc)
  simp only [Pi.sub_apply] at hi
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable_of_Icc hLη)
    (hm.intervalIntegrable_of_Icc hLη), integral_model_symbol hb hL hLη] at hi
  apply hi.trans
  have hfirst : C / (2 * L ^ 2) ≤ C / L ^ 2 :=
    div_le_div_of_nonneg_left hC (sq_pos_of_pos hL) (by nlinarith only [sq_nonneg L])
  have hlast : (η - L) * (C * η ^ 2 / R) ≤ C * η ^ 3 / R := by
    calc
      (η - L) * (C * η ^ 2 / R) ≤ η * (C * η ^ 2 / R) :=
        mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
      _ = C * η ^ 3 / R := by ring
  exact add_le_add hfirst hlast

end GiantVortex.CoreWKB
end
