module

public import GiantVortex.FiniteWeberBasis
public import GiantVortex.FiniteWeberEndpointAlgebra
import Mathlib.Tactic.NormNum

/-! Actual endpoint jets and coefficient formulas for a scalar frame. -/

public section
open Set
namespace GiantVortex.FiniteWeberBasis

/-- A position representation on a nondegenerate closed interval also gives
its genuine within derivative, including at both endpoints. -/
theorem representation_derivWithin {a b A B : ℝ} {d g F : ℝ → ℝ}
    (hab : a < b) (hd : ContDiffOn ℝ 2 d (Icc a b))
    (hg : ContDiffOn ℝ 2 g (Icc a b)) (hF : ContDiffOn ℝ 2 F (Icc a b))
    (hrep : ∀ x ∈ Icc a b, F x = A * d x + B * g x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin F (Icc a b) x =
      A * derivWithin d (Icc a b) x + B * derivWithin g (Icc a b) x := by
  exact ((uniqueDiffOn_Icc hab) x hx).eq_deriv _
    ((hF.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
    (((((hd.differentiableOn (by norm_num)) x hx).hasDerivWithinAt.const_mul A).fun_add
      (((hg.differentiableOn (by norm_num)) x hx).hasDerivWithinAt.const_mul B)).congr_of_mem
        (fun y hy => hrep y hy) hx)

/-- The unique coefficients can be read from the jets at any point of the
closed interval, not only at the endpoint used to construct the solution. -/
theorem representation_coefficients_at {a b A B : ℝ} {d g F : ℝ → ℝ}
    (hab : a < b) (hd : ContDiffOn ℝ 2 d (Icc a b))
    (hg : ContDiffOn ℝ 2 g (Icc a b)) (hF : ContDiffOn ℝ 2 F (Icc a b))
    (hrep : ∀ x ∈ Icc a b, F x = A * d x + B * g x)
    {x : ℝ} (hx : x ∈ Icc a b)
    (hW : d x * derivWithin g (Icc a b) x - derivWithin d (Icc a b) x * g x = 1) :
    A = F x * derivWithin g (Icc a b) x - derivWithin F (Icc a b) x * g x ∧
      B = d x * derivWithin F (Icc a b) x - derivWithin d (Icc a b) x * F x := by
  exact coefficients_eq_wronskians hW (hrep x hx)
    (representation_derivWithin hab hd hg hF hrep hx)

end GiantVortex.FiniteWeberBasis
end
