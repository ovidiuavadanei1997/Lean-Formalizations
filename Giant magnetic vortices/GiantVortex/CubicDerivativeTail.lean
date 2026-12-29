module

public import GiantVortex.CubicTailIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! An actual integrable cubic derivative bound gives a quadratic error to
the actual limiting value, including the closed-ray endpoint. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.CubicDerivativeTail

theorem abs_sub_limit_le {f fp : ℝ → ℝ} {L C m : ℝ} (hL : 0 < L)
    (hd : ∀ x ∈ Ici L, HasDerivWithinAt f (fp x) (Ici L) x)
    (hfp : ContinuousOn fp (Ici L)) (hb : ∀ x ∈ Ici L, ‖fp x‖ ≤ C / x ^ 3)
    (ht : Tendsto f atTop (𝓝 m)) {x : ℝ} (hx : L ≤ x) :
    |f x - m| ≤ C / (2 * x ^ 2) := by
  have hi := CubicTailIntegrals.integrableOn_of_norm_le_cube (hL.trans_le hx)
    (hfp.mono (Ici_subset_Ici.mpr hx)) (fun y hy => hb y (hx.trans hy))
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hd x hx).continuousWithinAt.mono (Ici_subset_Ici.mpr hx))
    (fun y hy => (hd y (hx.trans hy.le)).hasDerivAt (Ici_mem_nhds (hx.trans_lt hy)))
    (hi.mono_set Ioi_subset_Ici_self) ht
  exact calc
    |f x - m| = |m - f x| := abs_sub_comm _ _
    _ = |∫ y : ℝ in Ici x, fp y| := congrArg abs
      (by simpa only [integral_Ici_eq_integral_Ioi] using heq.symm)
    _ ≤ C / (2 * x ^ 2) := CubicTailIntegrals.abs_integral_Ici_le_cube
      (hL.trans_le hx) (fun y hy => hb y (hx.trans hy))

end GiantVortex.CubicDerivativeTail
end
