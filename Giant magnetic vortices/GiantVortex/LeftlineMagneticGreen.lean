module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import GiantVortex.WeberActualFirstPrimitive

public section

open Set MeasureTheory

namespace GiantVortex.LeftlineMagneticGreen

/-- Actual integrability and the two compatible Green jets on the closed left ray. -/
theorem green_integrable_jets
    {b : ℝ} {h : ℝ → ℝ}
    (hc : Continuous h)
    (hh : IntegrableOn h (Iic b))
    (hth : IntegrableOn (fun t : ℝ => t * h t) (Iic b)) :
    ∀ x : ℝ, x ≤ b →
      IntegrableOn (fun t : ℝ => (x - t) * h t) (Iic x) ∧
      HasDerivWithinAt
        (fun y : ℝ => ∫ t : ℝ in Iic y, (y - t) * h t)
        (∫ t : ℝ in Iic x, h t) (Iic b) x ∧
      HasDerivWithinAt
        (fun y : ℝ => ∫ t : ℝ in Iic y, h t)
        (h x) (Iic b) x := by
  intro x hx
  have hrestrict : ∀ y : ℝ, y ≤ b → IntegrableOn h (Iic y) := by
    intro y hy
    exact hh.mono_set (fun t ht => le_trans ht hy)
  have hmoment : ∀ y : ℝ, y ≤ b →
      IntegrableOn (fun t : ℝ => t * h t) (Iic y) := by
    intro y hy
    exact hth.mono_set (fun t ht => le_trans ht hy)
  have hfactor : ∀ y : ℝ, y ≤ b →
      (∫ t : ℝ in Iic y, (y - t) * h t) =
        y * (∫ t : ℝ in Iic y, h t) -
          (∫ t : ℝ in Iic y, t * h t) := by
    intro y hy
    simp_rw [sub_mul]
    rw [integral_sub ((hrestrict y hy).const_mul y) (hmoment y hy),
      integral_const_mul]
  have hH := GiantVortex.WeberActualModelKernel.cumulative_hasDerivWithinAt
    hh hc hx
  have hM := GiantVortex.WeberActualModelKernel.cumulative_hasDerivWithinAt
    hth (continuous_id.mul hc) hx
  have hD := ((hasDerivWithinAt_id x (Iic b)).mul hH).sub hM
  with_unfolding_all
    simp only [one_mul, id_eq, add_sub_cancel_right] at hD
  refine ⟨?_, ?_, hH⟩
  · apply (((hrestrict x hx).const_mul x).sub (hmoment x hx)).congr
    filter_upwards [] with t
    simp only [Pi.sub_apply, sub_mul]
  · apply hD.congr_of_mem
    · intro y hy
      simpa only [Pi.sub_apply, Pi.mul_apply, id_eq] using hfactor y hy
    · exact hx

end GiantVortex.LeftlineMagneticGreen

end
