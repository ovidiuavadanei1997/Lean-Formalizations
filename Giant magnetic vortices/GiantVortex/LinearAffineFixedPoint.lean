module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Ordinary affine contraction facts. The residual estimate is at the
other actual fixed point, with no false uniform affine-map distance bound. -/

public section

open scoped NNReal

namespace GiantVortex.LinearAffineFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtraction and absorption control arbitrary actual affine fixed points.
Only the first operator must have norm at most one half. -/
theorem norm_sub_affine_fixedPoints_le (L L₀ : E →L[ℝ] E) (h h₀ x x₀ : E)
    (hL : ‖L‖ ≤ (1 / 2 : ℝ))
    (hx : x = h + L x) (hx₀ : x₀ = h₀ + L₀ x₀) :
    ‖x - x₀‖ ≤ 2 * (‖h - h₀‖ + ‖L - L₀‖ * ‖x₀‖) := by
  have heq : x - x₀ = (h - h₀) + L (x - x₀) + (L - L₀) x₀ := by
    calc
      x - x₀ = (h + L x) - (h₀ + L₀ x₀) := congrArg₂ (fun u v : E => u - v) hx hx₀
      _ = _ := by
        rw [map_sub, sub_apply]
        abel
  have hb : ‖x - x₀‖ ≤ ‖h - h₀‖ + ‖L‖ * ‖x - x₀‖ + ‖L - L₀‖ * ‖x₀‖ := by
    calc
      ‖x - x₀‖ = ‖(h - h₀) + L (x - x₀) + (L - L₀) x₀‖ := congrArg norm heq
      _ ≤ ‖(h - h₀) + L (x - x₀)‖ + ‖(L - L₀) x₀‖ := norm_add_le _ _
      _ ≤ (‖h - h₀‖ + ‖L (x - x₀)‖) + ‖(L - L₀) x₀‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := add_le_add
        (add_le_add le_rfl (L.le_opNorm (x - x₀))) ((L - L₀).le_opNorm x₀)
  have hm := mul_le_mul_of_nonneg_right hL (norm_nonneg (x - x₀))
  nlinarith

/-- Every actual affine fixed point satisfies the produced factor-two bound. -/
theorem norm_affine_fixedPoint_le (L : E →L[ℝ] E) (h x : E)
    (hL : ‖L‖ ≤ (1 / 2 : ℝ)) (hx : x = h + L x) : ‖x‖ ≤ 2 * ‖h‖ := by
  simpa using norm_sub_affine_fixedPoints_le L 0 h 0 x 0 hL hx (by simp)

/-- An actual norm bound on a continuous linear operator produces a unique
fixed point of the actual affine map on the entire complete vector space. -/
theorem existsUnique_affine_fixedPoint [CompleteSpace E]
    (L : E →L[ℝ] E) (h : E) (hL : ‖L‖ ≤ (1 / 2 : ℝ)) :
    ∃! x : E, x = h + L x := by
  have hc : ContractingWith (1 / 2 : ℝ≥0) (fun x : E => h + L x) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    have hb := (L.le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg (x - y)))
    simpa only [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hb
  let x := hc.fixedPoint (fun x : E => h + L x)
  have hx : h + L x = x := hc.fixedPoint_isFixedPt
  refine ⟨x,hx.symm,?_⟩
  intro y hy
  exact hc.fixedPoint_unique (show Function.IsFixedPt (fun x : E => h + L x) y from hy.symm)

end GiantVortex.LinearAffineFixedPoint

end
