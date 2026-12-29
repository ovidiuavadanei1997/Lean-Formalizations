module

public import GiantVortex.IntervalWeightedNormAlgebra
public import GiantVortex.GaussianIntervalWeight
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Absorption of a one-third contraction in the literal comparison norm on
a pair of intrinsic interval jets. The value and derivative suprema remain
separate throughout. -/

public section
namespace GiantVortex.NonlinearLeft

theorem interval_pair_fixed_point_residual_bound {K T c q : ℝ} (ha : -1 < K)
    (P : (IntervalC1.Jet K T × IntervalC1.Jet K T) →
      (IntervalC1.Jet K T × IntervalC1.Jet K T))
    (z u : IntervalC1.Jet K T × IntervalC1.Jet K T) (hfix : P z = z) :
    let X := IntervalGaussian.jetNorm ha c q
    X ((P z).1-(P u).1)+X ((P z).2-(P u).2) ≤
      (1/3:ℝ)*(X (z.1-u.1)+X (z.2-u.2)) →
    X (z.1-u.1)+X (z.2-u.2) ≤
      (3/2:ℝ)*(X ((P u).1-u.1)+X ((P u).2-u.2)) := by
  intro X hlip
  have h1 : z.1-u.1 = ((P z).1-(P u).1)+((P u).1-u.1) := by rw [hfix]; abel
  have h2 : z.2-u.2 = ((P z).2-(P u).2)+((P u).2-u.2) := by rw [hfix]; abel
  have hb1 : X (z.1-u.1) ≤ X ((P z).1-(P u).1)+X ((P u).1-u.1) :=
    (congrArg X h1).trans_le (IntervalC1.jetNorm_add_le _ _ _ _ _ _)
  have hb2 : X (z.2-u.2) ≤ X ((P z).2-(P u).2)+X ((P u).2-u.2) :=
    (congrArg X h2).trans_le (IntervalC1.jetNorm_add_le _ _ _ _ _ _)
  linarith only [hb1,hb2,hlip]

end GiantVortex.NonlinearLeft
end
