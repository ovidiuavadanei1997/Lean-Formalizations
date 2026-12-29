module

public import GiantVortex.ScalarGaussianKernelBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Small Robin perturbations from the literal diagonal companion bound. -/

public section
open Set
namespace GiantVortex.ActualScalarComparisonInputs
open ScalarReductionOfOrder

/-- A quadratic slope error times the companion diagonal loses one polynomial factor. -/
theorem endpoint_product_bound {K T c Q R x σ : ℝ} {d : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hQ : 0 ≤ Q) (hR : 0 < R)
    (hdc : ContinuousOn d (Icc K T)) (hpos : ∀ s ∈ Icc K T, 0 < d s)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ Real.exp (-(4 * c) * (v ^ 2 - u ^ 2)))
    (hx : x ∈ Icc K T) (hσ : |σ| ≤ Q / R * (1 + x) ^ 2) :
    |σ * d x * companion d K x| ≤ Q / (4 * c) * (1 + x) / R := by
  have hdiag : companion d K x * d x ≤ 1 / ((4 * c) * (1 + x)) :=
    by simpa only [one_pow] using (companion_diagonal_gaussian_bound (A := 1) hK
      (by positivity : 0 < 4 * c) hdc hpos
      (fun u hu v hv huv => by simpa only [one_mul] using hratio u hu v hv huv) hx)
  have hcomp : 0 ≤ companion d K x := companion_nonneg hx.1 (hpos x hx).le
  have hmul := mul_le_mul hσ hdiag (mul_nonneg hcomp (hpos x hx).le)
    (by positivity : 0 ≤ Q / R * (1 + x) ^ 2)
  have heq : Q / R * (1 + x) ^ 2 * (1 / (4 * c * (1 + x))) = Q / (4 * c) * (1 + x) / R := by
    field_simp [ne_of_gt (by linarith only [hK, hx.1] : 0 < 1 + x)]
  simpa only [abs_mul, abs_of_pos (hpos x hx), abs_of_nonneg hcomp, mul_assoc,
    mul_comm (d x) (companion d K x)] using hmul.trans_eq heq

end GiantVortex.ActualScalarComparisonInputs
end
