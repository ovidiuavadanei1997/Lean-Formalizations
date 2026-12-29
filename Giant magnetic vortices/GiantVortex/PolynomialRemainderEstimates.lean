module

public import GiantVortex.EuclideanMonomialEstimates
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases

/-! Pure polynomial estimates with arbitrary real coefficients. -/

noncomputable section
@[expose] public section
namespace GiantVortex.PolynomialRemainderEstimates
open EuclideanMonomialEstimates
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A quadratic/cubic polynomial with three arbitrary real coefficients. -/
def polynomial (β p g : ℝ) (z : E) : E := WithLp.toLp 2 ![
  2 * g * z 0 * z 1 + p * (z 1) ^ 2 + z 0 * (z 1) ^ 2 +
    3 * β * p * (z 0) ^ 2 + β * (z 0) ^ 3,
  2 * g * (z 0) ^ 2 + 4 * p * z 0 * z 1 + 2 * z 1 * (z 0) ^ 2]

/-- Joint continuity in the arbitrary coefficients and argument. -/
theorem continuous_polynomial {X : Type*} [TopologicalSpace X]
    {β p g : X → ℝ} {z : X → E} (hβ : Continuous β) (hp : Continuous p)
    (hg : Continuous g) (hz : Continuous z) :
    Continuous (fun x => polynomial (β x) (p x) (g x) (z x)) := by
  unfold polynomial
  fun_prop

/-- Coefficient bound on the pointwise ball of radius T. -/
def bound (β p g T : ℝ) : ℝ :=
  4 * ‖g‖ + (5 + 3 * ‖β‖) * ‖p‖ + (6 + 2 * ‖β‖) * T

theorem bound_nonneg (β p g : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ bound β p g T := by
  unfold bound
  positivity

private theorem norm_add_five_le (a b c d e : ℝ) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  linarith only [norm_add_le a b, norm_add_le (a + b) c,
    norm_add_le (a + b + c) d, norm_add_le (a + b + c + d) e]

theorem norm_two_le (z : E) : ‖z‖ ≤ ‖z 0‖ + ‖z 1‖ := by
  have h := PiLp.norm_sq_eq_of_L2 _ z
  simp only [Fin.sum_univ_two] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [h, mul_nonneg (norm_nonneg (z 0)) (norm_nonneg (z 1))]

/-- A quadratic difference plus bounded cubic factors leaves exactly one difference factor. -/
theorem norm_polynomial_sub_le (β p g : ℝ) (z w : E) {T : ℝ}
    (hz : ‖z‖ ≤ T) (hw : ‖w‖ ≤ T) :
    ‖polynomial β p g z - polynomial β p g w‖ ≤
      bound β p g T * (‖z‖ + ‖w‖) * ‖z - w‖ := by
  let D := (‖z‖ + ‖w‖) * ‖z - w‖
  have h01 := norm_product_sub_le z w 0 1
  have h11 := norm_product_sub_le z w 1 1
  have h00 := norm_product_sub_le z w 0 0
  have h011 := norm_triple_sub_le z w 0 1 1 hz hw
  have h000 := norm_triple_sub_le z w 0 0 0 hz hw
  have h100 := norm_triple_sub_le z w 1 0 0 hz hw
  have h0 : ‖(polynomial β p g z - polynomial β p g w) 0‖ ≤
      (2 * ‖g‖ + ‖p‖ + 3 * ‖β‖ * ‖p‖ + (2 + 2 * ‖β‖) * T) * D := by
    have he : (polynomial β p g z - polynomial β p g w) 0 =
        (2 * g) * (z 0 * z 1 - w 0 * w 1) + p * (z 1 * z 1 - w 1 * w 1) +
        (z 0 * z 1 * z 1 - w 0 * w 1 * w 1) +
        (3 * β * p) * (z 0 * z 0 - w 0 * w 0) +
        β * (z 0 * z 0 * z 0 - w 0 * w 0 * w 0) := by
      change (2 * g * z 0 * z 1 + p * (z 1) ^ 2 + z 0 * (z 1) ^ 2 +
        3 * β * p * (z 0) ^ 2 + β * (z 0) ^ 3) -
        (2 * g * w 0 * w 1 + p * (w 1) ^ 2 + w 0 * (w 1) ^ 2 +
        3 * β * p * (w 0) ^ 2 + β * (w 0) ^ 3) = _
      ring
    rw [he]
    have ha := norm_add_five_le ((2 * g) * (z 0 * z 1 - w 0 * w 1))
      (p * (z 1 * z 1 - w 1 * w 1)) (z 0 * z 1 * z 1 - w 0 * w 1 * w 1)
      ((3 * β * p) * (z 0 * z 0 - w 0 * w 0))
      (β * (z 0 * z 0 * z 0 - w 0 * w 0 * w 0))
    simp only [norm_mul, Real.norm_ofNat] at ha
    have hb := mul_le_mul_of_nonneg_left h01 (show 0 ≤ 2 * ‖g‖ by positivity)
    have hc := mul_le_mul_of_nonneg_left h11 (norm_nonneg p)
    have hd := mul_le_mul_of_nonneg_left h00 (show 0 ≤ 3 * ‖β‖ * ‖p‖ by positivity)
    have he := mul_le_mul_of_nonneg_left h000 (norm_nonneg β)
    dsimp only [D]
    nlinarith only [ha, hb, hc, hd, he, h011]
  have h1 : ‖(polynomial β p g z - polynomial β p g w) 1‖ ≤
      (2 * ‖g‖ + 4 * ‖p‖ + 4 * T) * D := by
    have he : (polynomial β p g z - polynomial β p g w) 1 =
        (2 * g) * (z 0 * z 0 - w 0 * w 0) +
        (4 * p) * (z 0 * z 1 - w 0 * w 1) +
        2 * (z 1 * z 0 * z 0 - w 1 * w 0 * w 0) := by
      change (2 * g * (z 0) ^ 2 + 4 * p * z 0 * z 1 + 2 * z 1 * (z 0) ^ 2) -
        (2 * g * (w 0) ^ 2 + 4 * p * w 0 * w 1 + 2 * w 1 * (w 0) ^ 2) = _
      ring
    rw [he]
    have ha := norm_add_le ((2 * g) * (z 0 * z 0 - w 0 * w 0))
      ((4 * p) * (z 0 * z 1 - w 0 * w 1))
    have hb := norm_add_le
      ((2 * g) * (z 0 * z 0 - w 0 * w 0) + (4 * p) * (z 0 * z 1 - w 0 * w 1))
      (2 * (z 1 * z 0 * z 0 - w 1 * w 0 * w 0))
    simp only [norm_mul, Real.norm_ofNat] at ha hb
    have hc := mul_le_mul_of_nonneg_left h00 (show 0 ≤ 2 * ‖g‖ by positivity)
    have hd := mul_le_mul_of_nonneg_left h01 (show 0 ≤ 4 * ‖p‖ by positivity)
    dsimp only [D]
    nlinarith only [ha, hb, hc, hd, h100]
  exact (norm_two_le _).trans ((add_le_add h0 h1).trans_eq (by dsimp only [D, bound]; ring))

end GiantVortex.PolynomialRemainderEstimates
end
