module

public import GiantVortex.PrivateWeberRawQuantitativeBounds
public import GiantVortex.LeftlineModelRowsV1
public import GiantVortex.WeberGaussianSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform numerical model bounds on the common cutoff X>=4. The actual
raw model jets and unit normalization produce the model comparison and
logarithmic slope; neither a fixed-point equation nor a slope is an input. -/

public section

open Set Real Filter
open scoped Topology

namespace GiantVortex.LeftlineUniformScalarLogSlopeV1

open WeberActualModelKernel PrivateWeberModelKernel PrivateWeberVolterra

/-- A genuine positive-rate Gaussian over |x| has a global inverse-cube
majorant away from zero; no parameter-dependent eventual cutoff is used. -/
theorem gaussian_inverse_cube_bound {c x : ℝ} (hc : 0 < c) (hx : x ≠ 0) :
    Real.exp (-c * x ^ 2) / |x| ≤ (1 / c) / |x| ^ 3 := by
  have habs : 0 < |x| := abs_pos.mpr hx
  have hs : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hgauss : (c * x ^ 2) * Real.exp (-c * x ^ 2) ≤ 1 := by
    have h := (Real.mul_exp_neg_le_exp_neg_one (c * x ^ 2)).trans
      (Real.exp_le_one_iff.mpr (by norm_num : -(1 : ℝ) ≤ 0))
    simpa only [neg_mul] using h
  have he : Real.exp (-c * x ^ 2) ≤ (1 / c) / x ^ 2 := by
    apply (le_div_iff₀ hs).2
    apply (le_div_iff₀ hc).2
    nlinarith only [hgauss]
  calc
    Real.exp (-c * x ^ 2) / |x| ≤ ((1 / c) / x ^ 2) / |x| :=
      div_le_div_of_nonneg_right he habs.le
    _ = (1 / c) / |x| ^ 3 := by rw [← sq_abs x]; ring

/-- A single numerical cutoff4 works for every positive nu<=2. Actual model
jets and normalization give the5/7,9/7 cone and one common O(|x|^-3) constant.
The canonical raw quantitative theorem produces the substantive estimate. -/
theorem normalized_model_uniform_log_bounds {ν X : ℝ}
    (hν : 0 < ν) (hνtwo : ν ≤ 2) (hX : 4 ≤ X)
    (D E : C(Iic (-X), ℝ))
    (hjets : ∀ x : Iic (-X),
      HasDerivWithinAt (clamp D) (E x) (Iic (-X)) x.val ∧
      HasDerivWithinAt (clamp E) ((x.val ^ 2 / 4 - ν / 2) * D x) (Iic (-X)) x.val)
    (hnormal : Tendsto (fun x : Iic (-X) => D x / weight ν x.val)
      (comap (fun x : Iic (-X) => x.val) atBot) (𝓝 (1 : ℝ))) :
    ∀ x : Iic (-X), (5 / 7 : ℝ) * weight ν x.val ≤ D x ∧ 0 < D x ∧
      D x ≤ (9 / 7 : ℝ) * weight ν x.val ∧
      |E x / D x - (((ν - 1) / 2) / x.val - x.val / 2)| ≤ (72 / 5 : ℝ) / |x.val| ^ 3 := by
  have hb : |modelCoefficient ν| ≤ 4 := by
    have h := LeftlineModelRowsV1.abs_modelCoefficient_le hν
      (show ν ∈ Icc ν 2 from ⟨le_rfl, hνtwo⟩)
    norm_num only [LeftlineModelRowsV1.coefficientBound] at h
    linarith only [h]
  have hXone : 1 ≤ X := by linarith only [hX]
  have hXpos : 0 < X := by linarith only [hX]
  have hXsq : 16 ≤ X ^ 2 := by nlinarith only [hX, sq_nonneg (X - 4)]
  have hcut : 2 * ν ≤ X ^ 2 := by linarith only [hνtwo, hXsq]
  have hs : |modelCoefficient ν| / (2 * X ^ 2) ≤ (1 / 8 : ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hXpos))).2
    linarith only [hb, hXsq]
  have ht : (8 * |modelCoefficient ν| / 7) / X ^ 2 ≤ (2 / 7 : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hXpos)).2
    linarith only [hb, hXsq]
  let V : C(Iic (-X), ℝ × ℝ) :=
    ⟨fun x => (D x, E x), D.continuous.prodMk E.continuous⟩
  have hV : ∀ x : Iic (-X),
      HasDerivWithinAt (fun t : ℝ => (V ⟨min t (-X), min_le_right t (-X)⟩).1)
        (V x).2 (Iic (-X)) x.val ∧
      HasDerivWithinAt (fun t : ℝ => (V ⟨min t (-X), min_le_right t (-X)⟩).2)
        ((x.val ^ 2 / 4 - ν / 2) * (V x).1) (Iic (-X)) x.val := fun x => hjets x
  have hN : Tendsto (fun x : Iic (-X) => (V x).1 /
      (Real.rpow |x.val| ((ν - 1) / 2) * Real.exp (-(x.val ^ 2) / 4)))
      (comap (fun x : Iic (-X) => x.val) atBot) (𝓝 (1 : ℝ)) := by
    have heq : (fun x : Iic (-X) => (V x).1 /
        (Real.rpow |x.val| ((ν - 1) / 2) * Real.exp (-(x.val ^ 2) / 4))) =
        (fun x : Iic (-X) => D x / weight ν x.val) := by
      funext x
      have hxle : x.val ≤ -X := x.property
      rw [PrivateWeberStateBounds.weight_eq_goal_normalizer ν
        (by linarith only [hxle, hXpos] : x.val < 0)]
      rfl
    rw [heq]
    exact hnormal
  have hraw := PrivateWeberRawQuantitativeBounds.normalized_raw_state_quantitative_bounds
    hν hXone hcut hs ht V hV hN
  intro x
  have hxle : x.val ≤ -X := x.property
  have hxneg : x.val < 0 := by linarith only [hxle, hXpos]
  have hxabs : 0 < |x.val| := abs_pos.mpr hxneg.ne
  have hxsq : X ^ 2 ≤ x.val ^ 2 := by
    have hneg : X ≤ -x.val := by linarith only [hxle]
    simpa only [neg_sq] using (sq_le_sq₀ hXpos.le (neg_pos.mpr hxneg).le).2 hneg
  have hdev : |D x / weight ν x.val - 1| ≤ (2 / 7 : ℝ) := by
    have hh := (hraw x).2.2.1
    have hsmall : 8 * |modelCoefficient ν| / (7 * x.val ^ 2) ≤ (2 / 7 : ℝ) := by
      apply (div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_ne_zero hxneg.ne))).2
      linarith only [hb, hXsq, hxsq]
    exact hh.trans hsmall
  have hup : D x ≤ (9 / 7 : ℝ) * weight ν x.val := by
    apply (div_le_iff₀ (weight_pos ν hxneg)).mp
    linarith only [(abs_le.mp hdev).2]
  refine ⟨(hraw x).1, (hraw x).2.1, hup, (hraw x).2.2.2.trans ?_⟩
  have hcoef : 18 * |modelCoefficient ν| / 5 ≤ (72 / 5 : ℝ) := by linarith only [hb]
  calc
    18 * |modelCoefficient ν| / (5 * |x.val| ^ 3) =
        (18 * |modelCoefficient ν| / 5) / |x.val| ^ 3 := by ring
    _ ≤ (72 / 5 : ℝ) / |x.val| ^ 3 :=
      div_le_div_of_nonneg_right hcoef (pow_nonneg hxabs.le 3)

end GiantVortex.LeftlineUniformScalarLogSlopeV1

end
