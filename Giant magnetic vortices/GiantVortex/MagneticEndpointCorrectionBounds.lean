module

public import GiantVortex.IntervalGaussianCoordinateNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Bounds for the literal magnetic endpoint correction, with its radial loss retained. -/

public section
open Set
namespace GiantVortex.MagneticEndpointCorrection
theorem coefficient_bounds {R v α γ : ℝ} (hR : 1 ≤ R)
    (hv : R / 2 ≤ v) (hvR : v ≤ R) :
    |(α / v - γ) / 2| ≤ |α| + |γ| ∧
      2 * |(v * α + v ^ 2 * γ) / 2| ≤ R ^ 2 * (|α| + |γ|) := by
  have hv0 : 0 < v := by linarith only [hR, hv]
  constructor
  · rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    refine (div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [abs_div, abs_of_pos hv0]
    have hdiv : |α| / v ≤ 2 * |α| := (div_le_iff₀ hv0).mpr (by
      nlinarith only [hR, hv, mul_nonneg (abs_nonneg α)
        (show 0 ≤ 2 * v - 1 by linarith only [hR, hv])])
    linarith only [hdiv, abs_nonneg γ]
  · simp only [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
      mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hv0, abs_of_nonneg (sq_nonneg v), mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (hvR.trans (by nlinarith only [hR])) (abs_nonneg α))
      (mul_le_mul_of_nonneg_right
        (sq_le_sq₀ hv0.le (zero_le_one.trans hR) |>.mpr hvR) (abs_nonneg γ))

theorem homogeneous_coordinate_bounds {R u A B Q : ℝ} (hR : 1 ≤ R)
    (hu : R / 2 ≤ u) (huR : u ≤ R) (hQ : 0 ≤ Q)
    (hA : |A| ≤ Q) (hB : 2 * |B| ≤ R ^ 2 * Q) :
    |A * u + B / u| ≤ 3 * R * Q ∧ |-A + B / u ^ (2 : ℕ)| ≤ 3 * R * Q := by
  have hu0 : 0 < u := by linarith only [hR, hu]
  have hbv : |B| / u ≤ R * Q := (div_le_iff₀ hu0).mpr (by
    nlinarith only [hB, mul_le_mul_of_nonneg_left hu
      (mul_nonneg (zero_le_one.trans hR) hQ)])
  have hsq : R ^ 2 ≤ 4 * u ^ (2 : ℕ) := by
    nlinarith only [sq_nonneg (u - R / 2), mul_nonneg
      (show 0 ≤ u - R / 2 by linarith only [hu])
      (show 0 ≤ u + R / 2 by linarith only [hu0, hR])]
  have hbd : |B| / u ^ (2 : ℕ) ≤ 2 * Q := (div_le_iff₀ (sq_pos_of_pos hu0)).mpr (by
    nlinarith only [hB, mul_le_mul_of_nonneg_right hsq hQ])
  constructor
  · have hh : |A * u + B / u| ≤ |A| * u + |B| / u := by
      simpa only [abs_mul, abs_div, abs_of_pos hu0] using abs_add_le (A * u) (B / u)
    nlinarith only [hh, hbv, mul_le_mul hA huR hu0.le hQ, mul_nonneg (zero_le_one.trans hR) hQ]
  · have hh : |-A + B / u ^ (2 : ℕ)| ≤ |A| + |B| / u ^ (2 : ℕ) := by
      simpa only [abs_neg, abs_div, abs_pow, abs_of_pos hu0]
        using abs_add_le (-A) (B / u ^ (2 : ℕ))
    nlinarith only [hh, hA, hbd, mul_le_mul_of_nonneg_right hR hQ]

/-- Any uniform bounds on both coordinates give this literal Gaussian sum-norm bound.
The result is independent of the magnetic correction and permits `c = 0`. -/
theorem gaussian_norm_le_of_uniform_bound {K T c p A : ℝ}
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hp : 0 ≤ p) (hA : 0 ≤ A)
    (z : IntervalC1.Jet K T)
    (hv : ∀ x, |IntervalC1.value z x| ≤ A)
    (hd : ∀ x, |IntervalC1.velocity z x| ≤ A) :
    IntervalGaussian.jetNorm (by linarith only [hK]) c p z ≤
      2 * A * Real.exp (c * T ^ (2 : ℕ)) := by
  have hw : ∀ x : Icc K T, 1 ≤ Real.exp (c * T ^ (2 : ℕ)) *
      IntervalGaussian.weight (by linarith only [hK]) c p x := by
    intro x
    have hx0 : 0 ≤ (x : ℝ) := hK.trans x.property.1
    have hexp : 1 ≤ Real.exp
        (c * T ^ (2 : ℕ) - c * ((x : ℝ) ^ (2 : ℕ) - K ^ (2 : ℕ))) :=
      Real.one_le_exp_iff.mpr (by
        nlinarith only [mul_nonneg hc
          (show 0 ≤ T ^ (2 : ℕ) - ((x : ℝ) ^ (2 : ℕ) - K ^ (2 : ℕ)) by
            nlinarith only [(sq_le_sq₀ hx0 (hx0.trans x.property.2)).mpr x.property.2,
              sq_nonneg K])])
    simpa only [IntervalGaussian.weight, ContinuousMap.coe_mk, sub_eq_add_neg, neg_mul,
      Real.exp_add, mul_assoc, mul_left_comm] using one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (show 1 ≤ 1 + (x : ℝ) by linarith only [hx0]) hp) hexp
  have hb := IntervalGaussian.jetNorm_le_twice_of_coordinate_bound hK
    (mul_nonneg hA (Real.exp_pos _).le) z
    (fun x => (hv x).trans (by simpa only [mul_one, mul_assoc]
      using mul_le_mul_of_nonneg_left (hw x) hA))
    (fun x => (hd x).trans (by simpa only [mul_one, mul_assoc]
      using mul_le_mul_of_nonneg_left (hw x) hA))
  simpa only [mul_assoc] using hb

theorem endpoint_jetNorm_bound {K T R c p α γ : ℝ}
    (hK : 1 ≤ K) (hKT : K < T) (hhalf : 2 * T ≤ R)
    (hR : 1 ≤ R) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (z : IntervalC1.Jet K T)
    (hv : ∀ x, IntervalC1.value z x =
      ((α / (R - T) - γ) / 2) * (R - x) +
        (((R - T) * α + (R - T) ^ (2 : ℕ) * γ) / 2) / (R - x))
    (hd : ∀ x, IntervalC1.velocity z x =
      -((α / (R - T) - γ) / 2) +
        (((R - T) * α + (R - T) ^ (2 : ℕ) * γ) / 2) / (R - x) ^ (2 : ℕ)) :
    IntervalGaussian.jetNorm (by linarith only [hK]) c p z ≤
      6 * R * (1 + T) * Real.exp (c * T ^ (2 : ℕ)) *
        (|α| + |γ| / (1 + T)) := by
  have hcoeff := coefficient_bounds (α := α) (γ := γ) hR
    (show R / 2 ≤ R - T by linarith only [hhalf])
    (show R - T ≤ R by linarith only [hK, hKT])
  have hcoords : ∀ x, |IntervalC1.value z x| ≤ 3 * R * (|α| + |γ|) ∧
      |IntervalC1.velocity z x| ≤ 3 * R * (|α| + |γ|) := by
    intro x
    simpa only [hv x, hd x] using homogeneous_coordinate_bounds hR
      (show R / 2 ≤ R - (x : ℝ) by linarith only [hhalf, x.property.2])
      (show R - (x : ℝ) ≤ R by linarith only [hK, x.property.1])
      (add_nonneg (abs_nonneg α) (abs_nonneg γ)) hcoeff.1 hcoeff.2
  have hb := gaussian_norm_le_of_uniform_bound (zero_le_one.trans hK) hc hp
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (zero_le_one.trans hR))
      (add_nonneg (abs_nonneg α) (abs_nonneg γ))) z
    (fun x => (hcoords x).1) (fun x => (hcoords x).2)
  have hdata : |α| + |γ| ≤ (1 + T) * (|α| + |γ| / (1 + T)) := by
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt (show 0 < 1 + T by linarith only [hK, hKT]))]
    nlinarith only [mul_nonneg (show 0 ≤ T by linarith only [hK, hKT]) (abs_nonneg α)]
  nlinarith only [hb, mul_le_mul_of_nonneg_left hdata
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (zero_le_one.trans hR))
      (Real.exp_pos (c * T ^ (2 : ℕ))).le)]

end GiantVortex.MagneticEndpointCorrection
end
