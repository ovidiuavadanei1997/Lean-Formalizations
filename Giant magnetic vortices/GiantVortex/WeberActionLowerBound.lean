module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith

/-! The quadratic action lower bound in the projection proof, obtained
by integrating the actual linear lower bound on the positive momentum. -/

public section
open Set MeasureTheory
namespace GiantVortex.FiniteWeber

theorem quadratic_action_lower_bound {p : ℝ → ℝ} {L T K : ℝ}
    (hL : 0 ≤ L) (hLT : L ≤ T) (hT : 2 * L ≤ T) (hK : 0 < K)
    (hp : ContinuousOn p (Icc L T)) (hlower : ∀ x ∈ Icc L T, x ≤ K * p x) :
    T ^ 2 / (4 * K) ≤ ∫ x in L..T, p x := by
  have hT0 : 0 ≤ T := hL.trans hLT
  have hs : (2 * L) ^ 2 ≤ T ^ 2 :=
    (sq_le_sq₀ (mul_nonneg zero_le_two hL) hT0).mpr hT
  have hi : (∫ x in L..T, x / K) ≤ ∫ x in L..T, p x :=
    intervalIntegral.integral_mono_on hLT
      ((continuous_id.div_const K).intervalIntegrable L T) (hp.intervalIntegrable_of_Icc hLT)
      (fun x hx => (div_le_iff₀ hK).mpr (by simpa only [mul_comm] using hlower x hx))
  rw [intervalIntegral.integral_div, integral_id] at hi
  calc
    T ^ 2 / (4 * K) = (T ^ 2 / 4) / K := (div_div _ _ _).symm
    _ ≤ ((T ^ 2 - L ^ 2) / 2) / K :=
      div_le_div_of_nonneg_right (by nlinarith only [hs]) hK.le
    _ ≤ _ := hi

end GiantVortex.FiniteWeber
end
