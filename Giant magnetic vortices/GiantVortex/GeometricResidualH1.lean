module

public import GiantVortex.GeometricResidualPolynomial
public import GiantVortex.IntervalH1Classical
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Finite-window H¹ estimates for the literal geometric residual of arbitrary C² jets.
The uniform jet bounds are explicit hypotheses of this ordinary analytic helper;
this module does not claim to produce those bounds for radial minimizers. -/

noncomputable section
@[expose] public section
open Set MeasureTheory
namespace GiantVortex.GeometricResidualH1
open GeometricResidualPolynomial
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem reciprocal_bounds {L R y : ℝ} (hR : 2 ≤ R) (hRL : 2 * L ≤ R)
    (hy : y ∈ Icc (-L) L) :
    0 ≤ (R + y)⁻¹ ∧ (R + y)⁻¹ ≤ 1 ∧ (R + y)⁻¹ ≤ 2 / R ∧ R + y ≠ 0 := by
  have hp : 0 < R := by linarith only [hR]
  have hl : R / 2 ≤ R + y := by linarith only [hy.1, hRL]
  have h1 : 1 ≤ R + y := by linarith only [hl, hR]
  have hpos : 0 < R + y := by linarith only [h1]
  refine ⟨inv_nonneg.mpr hpos.le, ?_, ?_, ne_of_gt hpos⟩
  · simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h1
  · calc
      _ ≤ 1 / (R / 2) := by
        simpa only [one_div] using one_div_le_one_div_of_le (half_pos hp) hl
      _ = 2 / R := by ring

theorem hasDerivAt_reciprocal (R y : ℝ) (hr : R + y ≠ 0) :
    HasDerivAt (fun t => (R + t)⁻¹) (-((R + y)⁻¹) ^ 2) y := by
  have ha : HasDerivAt (fun t : ℝ => R + t) 1 y := (hasDerivAt_id y).const_add R
  convert ha.inv hr using 1
  simp only [one_div, inv_pow, neg_div]

theorem contDiffOn_reciprocal {L R : ℝ} (hR : 2 ≤ R) (hRL : 2 * L ≤ R) :
    ContDiffOn ℝ 1 (fun t => (R + t)⁻¹) (Icc (-L) L) := by
  apply ContDiffOn.inv (contDiffOn_const.add contDiffOn_id)
  intro y hy
  exact (reciprocal_bounds hR hRL hy).2.2.2

/-- The residual as an element of the full H¹ space, with its actual derivative. -/
def toH1 {L R : ℝ} (hL : 0 < L) (hR : 2 ≤ R) (hRL : 2 * L ≤ R)
    (u v w : ℝ → E) (hu : ContDiffOn ℝ 1 u (Icc (-L) L))
    (hv : ContDiffOn ℝ 1 v (Icc (-L) L)) (hw : ContinuousOn w (Icc (-L) L))
    (hdu : ∀ y ∈ Icc (-L) L, HasDerivAt u (v y) y)
    (hdv : ∀ y ∈ Icc (-L) L, HasDerivAt v (w y) y) : IntervalH1 E (-L) L :=
  IntervalH1Analysis.ofC1 (by linarith only [hL])
    (fun y => value (R + y)⁻¹ (u y) (v y))
    (fun y => first (R + y)⁻¹ (u y) (v y) (w y))
    (contDiffOn_value (contDiffOn_reciprocal hR hRL) hu hv)
    (continuousOn_first (contDiffOn_reciprocal hR hRL).continuousOn
      hu.continuousOn hv.continuousOn hw)
    (fun y hy => hasDerivAt_value
      (hasDerivAt_reciprocal R y (reciprocal_bounds hR hRL hy).2.2.2)
      (hdu y hy) (hdv y hy))

theorem coeFn_toH1_value {L R : ℝ} (hL : 0 < L) (hR : 2 ≤ R) (hRL : 2 * L ≤ R)
    (u v w : ℝ → E) (hu : ContDiffOn ℝ 1 u (Icc (-L) L))
    (hv : ContDiffOn ℝ 1 v (Icc (-L) L)) (hw : ContinuousOn w (Icc (-L) L))
    (hdu : ∀ y ∈ Icc (-L) L, HasDerivAt u (v y) y)
    (hdv : ∀ y ∈ Icc (-L) L, HasDerivAt v (w y) y) :
    IntervalH1Analysis.component 0 (toH1 hL hR hRL u v w hu hv hw hdu hdv)
      =ᵐ[volume.restrict (Icc (-L) L)] fun y => value (R + y)⁻¹ (u y) (v y) := by
  unfold toH1
  rw [IntervalH1Analysis.component_ofC1_zero]
  exact IntervalH2Analysis.coeFn_continuousOnToLp (by linarith only [hL]) _ _

theorem coeFn_toH1_derivative {L R : ℝ} (hL : 0 < L) (hR : 2 ≤ R) (hRL : 2 * L ≤ R)
    (u v w : ℝ → E) (hu : ContDiffOn ℝ 1 u (Icc (-L) L))
    (hv : ContDiffOn ℝ 1 v (Icc (-L) L)) (hw : ContinuousOn w (Icc (-L) L))
    (hdu : ∀ y ∈ Icc (-L) L, HasDerivAt u (v y) y)
    (hdv : ∀ y ∈ Icc (-L) L, HasDerivAt v (w y) y) :
    IntervalH1Analysis.component 1 (toH1 hL hR hRL u v w hu hv hw hdu hdv)
      =ᵐ[volume.restrict (Icc (-L) L)] fun y => first (R + y)⁻¹ (u y) (v y) (w y) := by
  unfold toH1
  rw [IntervalH1Analysis.component_ofC1_one]
  exact IntervalH2Analysis.coeFn_continuousOnToLp (by linarith only [hL]) _ _

theorem norm_toH1_le {L R : ℝ} (hL : 0 < L) (hR : 2 ≤ R) (hRL : 2 * L ≤ R)
    (u v w : ℝ → E) (hu : ContDiffOn ℝ 1 u (Icc (-L) L))
    (hv : ContDiffOn ℝ 1 v (Icc (-L) L)) (hw : ContinuousOn w (Icc (-L) L))
    (hdu : ∀ y ∈ Icc (-L) L, HasDerivAt u (v y) y)
    (hdv : ∀ y ∈ Icc (-L) L, HasDerivAt v (w y) y)
    {M : ℝ} (hM : 0 ≤ M)
    (hum : ∀ y ∈ Icc (-L) L, ‖u y‖ ≤ M)
    (hvm : ∀ y ∈ Icc (-L) L, ‖v y‖ ≤ M)
    (hwm : ∀ y ∈ Icc (-L) L, ‖w y‖ ≤ M) :
    ‖toH1 hL hR hRL u v w hu hv hw hdu hdv‖ ≤ 20 * Real.sqrt (2 * L) * M / R := by
  have hRp : 0 < R := by linarith only [hR]
  have ha : ∀ y ∈ Icc (-L) L, ‖value (R + y)⁻¹ (u y) (v y)‖ ≤ 6 * M / R := by
    intro y hy
    obtain ⟨hd, hd1, hdR, _⟩ := reciprocal_bounds hR hRL hy
    calc
      _ ≤ 3 * (R + y)⁻¹ * M := norm_value_le hd hd1 hM _ _ (hum y hy) (hvm y hy)
      _ ≤ 3 * (2 / R) * M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdR (by norm_num)) hM
      _ = _ := by ring
  have hb : ∀ y ∈ Icc (-L) L, ‖first (R + y)⁻¹ (u y) (v y) (w y)‖ ≤ 14 * M / R := by
    intro y hy
    obtain ⟨hd, hd1, hdR, _⟩ := reciprocal_bounds hR hRL hy
    calc
      _ ≤ 7 * (R + y)⁻¹ * M := norm_first_le hd hd1 _ _ _ (hum y hy) (hvm y hy) (hwm y hy)
      _ ≤ 7 * (2 / R) * M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdR (by norm_num)) hM
      _ = _ := by ring
  exact (IntervalH1Analysis.norm_ofC1_le (by linarith only [hL]) _ _ _ _ _
    (by positivity : 0 ≤ 6 * M / R) (by positivity : 0 ≤ 14 * M / R) ha hb).trans_eq (by
      rw [show L - -L = 2 * L by ring]
      ring)

end GiantVortex.GeometricResidualH1
end
