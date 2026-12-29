module

public import GiantVortex.LeftlineDampedMagneticResponseJetsV1
public import GiantVortex.LeftlineScalarForcingGaussianV1
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual cumulative-integral error bounds from source moments and genuine
operator/fixed-point bounds. No velocity-operator bound or target endpoint
estimate is supplied. Actual L1 precedes every integral norm estimate. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CoupledModeErrorBounds

open WeberActualModelKernel PrivateGaussianMoments

/-- The literal magnetic CDF has the actual 2/3 bound. Source position and
velocity formulas then give 4/3 and 5/3 respectively, without a velocity
operator or a derivative of a bounded fixed-point input. -/
theorem actual_magnetic_cdf_bounds {Y δ : ℝ} (hδ : 0 < δ)
    (h0 p p1 ψ ψp : C(Iic (-Y), ℝ))
    (hh0pos : ∀ y, 0 ≤ h0 y) (hppos : ∀ y, 0 ≤ p y)
    (hh0 : IntegrableOn (clamp h0) (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * clamp h0 t) (Iic (-Y)))
    (S M : (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ))
    (hS : ‖S‖ ≤ (1 / 4 : ℝ)) (hM : ‖M‖ ≤ (1 / 4 : ℝ))
    (u : Ici Y →ᵇ ℝ) (hu : ‖u‖ ≤ (4 / 3 : ℝ))
    (hp1 : ∀ y : Iic (-Y), p1 y = ∫ t : ℝ in Iic y.val, clamp h0 t)
    (hψ : ∀ y : Iic (-Y), ψ y = p y * u (projIci Y (-y.val)))
    (hψp : ∀ y : Iic (-Y), ψp y = p1 y + ∫ t : ℝ in Iic y.val,
      clamp h0 t * exp (-δ * t ^ 2) * ((S + M) u) (projIci Y (-t))) :
    let g : ℝ → ℝ := fun t => clamp h0 t * exp (-δ * t ^ 2) * ((S + M) u) (projIci Y (-t))
    IntegrableOn g (Iic (-Y)) ∧ IntegrableOn (fun t : ℝ => t * g t) (Iic (-Y)) ∧
      ‖(S + M) u‖ ≤ (2 / 3 : ℝ) ∧
      ∀ y : Iic (-Y), 0 ≤ p1 y ∧
        |∫ t : ℝ in Iic y.val, g t| ≤ (2 / 3 : ℝ) * p1 y ∧
        |ψ y| ≤ (4 / 3 : ℝ) * p y ∧ |ψp y| ≤ (5 / 3 : ℝ) * p1 y := by
  let F : Ici Y →ᵇ ℝ := (S + M) u
  let g : ℝ → ℝ := fun t => clamp h0 t * exp (-δ * t ^ 2) * F (projIci Y (-t))
  have hg := DampedMagneticResponse.damped_forcing_actual_moments hδ h0 hh0 hth0 F
  have hFnorm : ‖F‖ ≤ (2 / 3 : ℝ) := by
    calc
      ‖F‖ ≤ ‖S + M‖ * ‖u‖ := (S + M).le_opNorm u
      _ ≤ (‖S‖ + ‖M‖) * ‖u‖ := mul_le_mul_of_nonneg_right (norm_add_le S M) (norm_nonneg u)
      _ ≤ (1 / 4 + 1 / 4 : ℝ) * (4 / 3) :=
        mul_le_mul (add_le_add hS hM) hu (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hhpos (t : ℝ) : 0 ≤ clamp h0 t := hh0pos _
  have hpoint (t : ℝ) : ‖g t‖ ≤ ‖F‖ * clamp h0 t := by
    have he : exp (-δ * t ^ 2) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (sq_nonneg t))
    change ‖clamp h0 t * exp (-δ * t ^ 2) * F (projIci Y (-t))‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hhpos t),
      Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    calc
      (clamp h0 t * exp (-δ * t ^ 2)) * ‖F (projIci Y (-t))‖ ≤
          (clamp h0 t * 1) * ‖F‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left he (hhpos t)) (F.norm_coe_le_norm _)
          (norm_nonneg _) (by simpa only [mul_one] using hhpos t)
      _ = _ := by ring
  refine ⟨hg.2.1, hg.2.2, hFnorm, ?_⟩
  intro y
  have hp1pos : 0 ≤ p1 y := by rw [hp1 y]; exact setIntegral_nonneg measurableSet_Iic (fun t _ => hhpos t)
  have hgi : IntegrableOn g (Iic y.val) := hg.2.1.mono_set (Iic_subset_Iic.mpr y.property)
  have hhi : IntegrableOn (fun t : ℝ => ‖F‖ * clamp h0 t) (Iic y.val) :=
    (hh0.mono_set (Iic_subset_Iic.mpr y.property)).const_mul ‖F‖
  have hCDF : |∫ t : ℝ in Iic y.val, g t| ≤ (2 / 3 : ℝ) * p1 y := by
    calc
      |∫ t : ℝ in Iic y.val, g t| = ‖∫ t : ℝ in Iic y.val, g t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t : ℝ in Iic y.val, ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in Iic y.val, ‖F‖ * clamp h0 t :=
        setIntegral_mono_on hgi.norm hhi measurableSet_Iic (fun t _ => hpoint t)
      _ = ‖F‖ * p1 y := by rw [integral_const_mul, hp1 y]
      _ ≤ (2 / 3 : ℝ) * p1 y := mul_le_mul_of_nonneg_right hFnorm hp1pos
  refine ⟨hp1pos, hCDF, ?_, ?_⟩
  · rw [hψ y, abs_mul, abs_of_nonneg (hppos y)]
    have hv : |u (projIci Y (-y.val))| ≤ (4 / 3 : ℝ) :=
      (show |u (projIci Y (-y.val))| ≤ ‖u‖ by
        simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (projIci Y (-y.val))).trans hu
    exact (mul_le_mul_of_nonneg_left hv (hppos y)).trans_eq (mul_comm _ _)
  · rw [hψp y]
    calc
      |p1 y + ∫ t : ℝ in Iic y.val, g t| ≤ |p1 y| + |∫ t : ℝ in Iic y.val, g t| := abs_add_le _ _
      _ ≤ p1 y + (2 / 3 : ℝ) * p1 y := by rw [abs_of_nonneg hp1pos]; exact add_le_add le_rfl hCDF
      _ = _ := by ring

/-- The same fixed-Y numeric forcing cuts produce actual inner/outer L1
and the uniform 4B/3 CDF bound for an actual reflected bounded input. -/
theorem actual_scalar_cdf_bound
    {alo ahi klo khi a k Y L B : ℝ} (hklo : 0 < klo) (hY : 1 ≤ Y)
    (hL : 0 < L) (hB : 0 ≤ B)
    (hcut1 : (max |4 * alo| |4 * ahi| + 2) / (2 * klo) ≤ Y ^ 2)
    (hcut2 : (max |2 * alo - 1| |2 * ahi - 1| + 2) / klo ≤ Y ^ 2)
    (ha : a ∈ Icc alo ahi) (hk : k ∈ Icc klo khi)
    (D c p f : C(Iic (-Y), ℝ))
    (hLower : ∀ y : Iic (-Y), L * density a (k / 2) (-y.val) ≤ D y)
    (hForce : ∀ y, |D y * c y * p y| ≤ B * density (4 * a) (2 * k) (-y.val))
    (u : Ici Y →ᵇ ℝ) (hu : ‖u‖ ≤ (4 / 3 : ℝ))
    (hf : ∀ y : Iic (-Y), f y = c y * p y * u (projIci Y (-y.val))) :
    IntegrableOn (fun t : ℝ => clamp D t * clamp f t) (Iic (-Y)) ∧
      IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ *
        ∫ t : ℝ in Iic s, clamp D t * clamp f t) (Iic (-Y)) ∧
      ∀ y : Iic (-Y), |∫ t : ℝ in Iic y.val, clamp D t * clamp f t| ≤
        ((B * (4 / 3 : ℝ)) / (2 * klo)) * density (4 * a - 1) (2 * k) (-y.val) := by
  have hbound (y : Iic (-Y)) : |D y * f y| ≤
      (B * (4 / 3 : ℝ)) * density (4 * a) (2 * k) (-y.val) := by
    have hy : 0 < -y.val := by have hy : y.val ≤ -Y := y.property; linarith only [hy, hY]
    have huval : |u (projIci Y (-y.val))| ≤ (4 / 3 : ℝ) :=
      (show |u (projIci Y (-y.val))| ≤ ‖u‖ by
        simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (projIci Y (-y.val))).trans hu
    calc
      |D y * f y| = |D y * c y * p y| * |u (projIci Y (-y.val))| := by rw [hf]; simp only [abs_mul]; ring
      _ ≤ (B * density (4 * a) (2 * k) (-y.val)) * (4 / 3 : ℝ) :=
        mul_le_mul (hForce y) huval (abs_nonneg _) (mul_nonneg hB (density_pos _ _ hy).le)
      _ = _ := by ring
  have hlower (t : ℝ) (ht : t ∈ Iic (-Y)) : L * density a (k / 2) (-t) ≤ clamp D t := by
    rw [clamp_apply D ht]; exact hLower ⟨t, ht⟩
  have hforce (t : ℝ) (ht : t ∈ Iic (-Y)) : |clamp D t * clamp f t| ≤
      (B * (4 / 3 : ℝ)) * density (4 * a) (2 * k) (-t) := by
    rw [clamp_apply D ht, clamp_apply f ht]; exact hbound ⟨t, ht⟩
  have hb := LeftlineScalarForcingGaussianV1.scalar_forcing_outer_bounds hklo hY
    hcut1 hcut2 ha hk (le_rfl : Y ≤ Y) hL (mul_nonneg hB (by norm_num))
    (clamp D) (clamp f) (clamp_continuous D).continuousOn (clamp_continuous f).continuousOn hlower hforce
  exact ⟨hb.1, hb.2.1, fun y => (hb.2.2 y y.property).1⟩

end GiantVortex.CoupledModeErrorBounds

end
