module

public import GiantVortex.CoarseLPScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open MeasureTheory Set Filter
open scoped Topology

namespace GiantVortex.RightTailScalar

theorem weighted_stable_response_bound {a r gamma M Y : ℝ} {f : ℝ → ℝ}
    (hra : r < a) (hrg : r < gamma) (hM : 0 ≤ M)
    (hf : ContinuousOn f (Ici Y))
    (hBound : ∀ s ∈ Ici Y, |f s| ≤ M * Real.exp (-gamma * s)) :
    ∀ y : ℝ, Y ≤ y →
      |∫ s in Y..y, Real.exp (-a * (y - s)) * f s| ≤
        (M * Real.exp (-(gamma - r) * Y) / (a - r)) * Real.exp (-r * y) :=
by
  have hg : ContinuousOn (fun s => Real.exp (r * s) * f s) (Ici Y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf
  have hgBound : ∀ s ∈ Ici Y,
      |Real.exp (r * s) * f s| ≤ M * Real.exp (-(gamma - r) * s) := by
    intro s hs
    calc
      |Real.exp (r * s) * f s| = Real.exp (r * s) * |f s| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (r * s) * (M * Real.exp (-gamma * s)) :=
        mul_le_mul_of_nonneg_left (hBound s hs) (le_of_lt (Real.exp_pos _))
      _ = M * (Real.exp (r * s) * Real.exp (-gamma * s)) := by ring
      _ = M * Real.exp (-(gamma - r) * s) := by
        rw [← Real.exp_add]
        congr 2; ring
  have hb : ∀ y : ℝ, Y ≤ y →
      IntervalIntegrable
          (fun s => Real.exp (-(a - r) * (y - s)) * (Real.exp (r * s) * f s))
          volume Y y ∧
        |∫ s in Y..y,
          Real.exp (-(a - r) * (y - s)) * (Real.exp (r * s) * f s)| ≤
          M * Real.exp (-(gamma - r) * Y) / (a - r) := by
    exact GiantVortex.CoarseLPScalar.stable_response_bounds
      (sub_pos.mpr hra) (sub_pos.mpr hrg) hM hg hgBound
  intro y hy
  have hidentity :
      (∫ s in Y..y, Real.exp (-a * (y - s)) * f s) =
        Real.exp (-r * y) *
          ∫ s in Y..y,
            Real.exp (-(a - r) * (y - s)) * (Real.exp (r * s) * f s) := by
    calc
      (∫ s in Y..y, Real.exp (-a * (y - s)) * f s) =
          ∫ s in Y..y, Real.exp (-r * y) *
            (Real.exp (-(a - r) * (y - s)) * (Real.exp (r * s) * f s)) := by
        apply intervalIntegral.integral_congr
        intro s hs
        simp only [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  calc
    |∫ s in Y..y, Real.exp (-a * (y - s)) * f s| =
        Real.exp (-r * y) *
          |∫ s in Y..y,
            Real.exp (-(a - r) * (y - s)) * (Real.exp (r * s) * f s)| := by
      rw [hidentity, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-r * y) *
        (M * Real.exp (-(gamma - r) * Y) / (a - r)) :=
      mul_le_mul_of_nonneg_left (hb y hy).2 (le_of_lt (Real.exp_pos _))
    _ = (M * Real.exp (-(gamma - r) * Y) / (a - r)) *
        Real.exp (-r * y) := by ring

end GiantVortex.RightTailScalar

end
