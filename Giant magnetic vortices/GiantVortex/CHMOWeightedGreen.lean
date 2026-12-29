module

public import GiantVortex.CHMOLeftSpace
public import GiantVortex.CHMOTailBounds
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The actual weighted Green operator on a CHMO half-line

The operator is constructed from its normalized integral formula only after
convergence, continuity, and a uniform bound have been proved. The forcing
uses the explicit clamp extension from `CHMOLeftSpace`; on every integration
region this agrees with the original half-line function.
-/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace GiantVortex.CHMO

/-- The squared spectral gap is positive for the admissible rates. -/
theorem weightedGreen_gap_pos {q p : ℝ} (hq : 0 < q) (hqp : q < p) :
    0 < p ^ 2 - q ^ 2 := by
  have h := mul_pos (sub_pos.mpr hqp) (by linarith : 0 < p + q)
  nlinarith only [h]

/-- The explicit extension supplies the required exponential forcing bound. -/
theorem exp_extendLeft_abs_le (p X : ℝ) (h : Iic X →ᵇ ℝ) (t : ℝ) :
    |Real.exp (p * t) * extendLeft X h t| ≤ ‖h‖ * Real.exp (p * t) := by
  have hh : |extendLeft X h t| ≤ ‖h‖ := by
    simpa only [Real.norm_eq_abs, norm_extendLeft] using (extendLeft X h).norm_coe_le_norm t
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (p * t) * |extendLeft X h t| ≤ Real.exp (p * t) * ‖h‖ :=
      mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- Every actual bounded-continuous input produces an integrable Green
forcing. The assertion applies at every source point `x≤X`. -/
theorem integrableOn_weightedGreen_integrand {q p X : ℝ}
    (hq : 0 < q) (hqp : q < p) (h : Iic X →ᵇ ℝ) (x : Iic X) :
    IntegrableOn
      (fun t : ℝ => Real.sinh (q * ((x : ℝ) - t)) / q *
        (Real.exp (p * t) * extendLeft X h t)) (Iic (x : ℝ)) := by
  apply integrableOn_left_kernel_mul_of_bound hq hqp (norm_nonneg h)
  · have hc : Continuous (fun t : ℝ => Real.exp (p * t) * extendLeft X h t) := by fun_prop
    exact hc.aestronglyMeasurable
  · intro t _
    exact exp_extendLeft_abs_le p X h t

/-- Literal normalized integral value at a genuine point of the half-line.
Both proof parameters restrict the public carrier to admissible rates. -/
@[expose] noncomputable def weightedGreenValue {q p X : ℝ}
    (_hq : 0 < q) (_hqp : q < p) (h : Iic X →ᵇ ℝ) (x : Iic X) : ℝ :=
  Real.exp (-q * (x : ℝ)) *
    (∫ t : ℝ in Iic (x : ℝ), Real.sinh (q * ((x : ℝ) - t)) / q *
      (Real.exp (p * t) * extendLeft X h t))

/-- The normalized integral is continuous on the actual half-line carrier. -/
theorem continuous_weightedGreenValue {q p X : ℝ}
    (hq : 0 < q) (hqp : q < p) (h : Iic X →ᵇ ℝ) :
    Continuous (weightedGreenValue hq hqp h) := by
  have hc : Continuous (fun t : ℝ => Real.exp (p * t) * extendLeft X h t) := by fun_prop
  have hcont := continuousOn_normalized_left_convolution (X := X) hq hqp (norm_nonneg h)
    hc.aestronglyMeasurable (fun t _ => exp_extendLeft_abs_le p X h t)
  exact hcont.domRestrict

/-- The sharp pointwise tail estimate gives the operator's uniform bound. -/
theorem norm_weightedGreenValue_le {q p X : ℝ}
    (hq : 0 < q) (hqp : q < p) (h : Iic X →ᵇ ℝ) (x : Iic X) :
    ‖weightedGreenValue hq hqp h x‖ ≤
      (Real.exp ((p - q) * X) / (p ^ 2 - q ^ 2)) * ‖h‖ := by
  have hc : Continuous (fun t : ℝ => Real.exp (p * t) * extendLeft X h t) := by fun_prop
  have hb := abs_integral_left_kernel_mul_le (x := (x : ℝ)) hq hqp (norm_nonneg h)
    hc.aestronglyMeasurable (fun t _ => exp_extendLeft_abs_le p X h t)
  have he : Real.exp (-q * (x : ℝ)) * Real.exp (p * (x : ℝ)) =
      Real.exp ((p - q) * (x : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hem : Real.exp ((p - q) * (x : ℝ)) ≤ Real.exp ((p - q) * X) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left x.property (sub_pos.mpr hqp).le)
  rw [weightedGreenValue, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-q * (x : ℝ)) *
        |∫ t : ℝ in Iic (x : ℝ), Real.sinh (q * ((x : ℝ) - t)) / q *
          (Real.exp (p * t) * extendLeft X h t)| ≤
      Real.exp (-q * (x : ℝ)) *
        (‖h‖ * Real.exp (p * (x : ℝ)) / (p ^ 2 - q ^ 2)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = Real.exp ((p - q) * (x : ℝ)) / (p ^ 2 - q ^ 2) * ‖h‖ := by
      rw [← mul_div_assoc, mul_left_comm, he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hem (weightedGreen_gap_pos hq hqp).le) (norm_nonneg h)

/-- Actual bounded continuous output of the normalized integral formula. -/
@[expose] noncomputable def weightedGreenBCF {q p X : ℝ}
    (hq : 0 < q) (hqp : q < p) (h : Iic X →ᵇ ℝ) : Iic X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (weightedGreenValue hq hqp h)
    (continuous_weightedGreenValue hq hqp h)
    ((Real.exp ((p - q) * X) / (p ^ 2 - q ^ 2)) * ‖h‖)
    (norm_weightedGreenValue_le hq hqp h)

/-- The BCF construction preserves the literal integral formula. -/
theorem weightedGreenBCF_apply {q p X : ℝ}
    (hq : 0 < q) (hqp : q < p) (h : Iic X →ᵇ ℝ) (x : Iic X) :
    weightedGreenBCF hq hqp h x = Real.exp (-q * (x : ℝ)) *
      (∫ t : ℝ in Iic (x : ℝ), Real.sinh (q * ((x : ℝ) - t)) / q *
        (Real.exp (p * t) * extendLeft X h t)) := rfl

/-- The BCF map obeys the same operator estimate before bundling linearity. -/
theorem norm_weightedGreenBCF_le {q p X : ℝ}
    (hq : 0 < q) (hqp : q < p) (h : Iic X →ᵇ ℝ) :
    ‖weightedGreenBCF hq hqp h‖ ≤
      (Real.exp ((p - q) * X) / (p ^ 2 - q ^ 2)) * ‖h‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (div_nonneg (Real.exp_pos _).le (weightedGreen_gap_pos hq hqp).le)
      (norm_nonneg h))).2
  intro x
  exact norm_weightedGreenValue_le hq hqp h x

/-- Additivity uses integrability of both actual input forcings. -/
theorem weightedGreenBCF_add {q p X : ℝ}
    (hq : 0 < q) (hqp : q < p) (f g : Iic X →ᵇ ℝ) :
    weightedGreenBCF hq hqp (f + g) =
      weightedGreenBCF hq hqp f + weightedGreenBCF hq hqp g := by
  apply BoundedContinuousFunction.ext
  intro x
  have hf := integrableOn_weightedGreen_integrand hq hqp f x
  have hg := integrableOn_weightedGreen_integrand hq hqp g x
  have he (t : ℝ) : extendLeft X (f + g) t = extendLeft X f t + extendLeft X g t := rfl
  change weightedGreenValue hq hqp (f + g) x =
    weightedGreenValue hq hqp f x + weightedGreenValue hq hqp g x
  unfold weightedGreenValue
  simp only [he, mul_add]
  rw [integral_add hf hg, mul_add]

/-- Real scalar multiplication commutes with the normalized integral. -/
theorem weightedGreenBCF_smul {q p X : ℝ}
    (hq : 0 < q) (hqp : q < p) (c : ℝ) (f : Iic X →ᵇ ℝ) :
    weightedGreenBCF hq hqp (c • f) = c • weightedGreenBCF hq hqp f := by
  apply BoundedContinuousFunction.ext
  intro x
  have he (t : ℝ) : extendLeft X (c • f) t = c * extendLeft X f t := rfl
  have hi :
      (fun t : ℝ => Real.sinh (q * ((x : ℝ) - t)) / q *
        (Real.exp (p * t) * extendLeft X (c • f) t)) =
      (fun t : ℝ => c * (Real.sinh (q * ((x : ℝ) - t)) / q *
        (Real.exp (p * t) * extendLeft X f t))) := by
    funext t
    rw [he]
    ring
  simp only [weightedGreenBCF_apply]
  rw [hi, integral_const_mul]
  change Real.exp (-q * (x : ℝ)) * (c * _) = c * (Real.exp (-q * (x : ℝ)) * _)
  ring

/-- The normalized left Green integral is a real continuous linear operator. -/
@[expose] noncomputable def weightedGreen {q p X : ℝ}
    (hq : 0 < q) (hqp : q < p) : (Iic X →ᵇ ℝ) →L[ℝ] (Iic X →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := weightedGreenBCF hq hqp
      map_add' := weightedGreenBCF_add hq hqp
      map_smul' := weightedGreenBCF_smul hq hqp }
    (Real.exp ((p - q) * X) / (p ^ 2 - q ^ 2))
    (norm_weightedGreenBCF_le hq hqp)

/-- Defining equation of the bundled continuous linear Green operator. -/
theorem weightedGreen_apply {q p X : ℝ}
    (hq : 0 < q) (hqp : q < p) (h : Iic X →ᵇ ℝ) (x : Iic X) :
    weightedGreen hq hqp h x = Real.exp (-q * (x : ℝ)) *
      (∫ t : ℝ in Iic (x : ℝ), Real.sinh (q * ((x : ℝ) - t)) / q *
        (Real.exp (p * t) * extendLeft X h t)) := rfl

/-- Sharp norm bound for the actual continuous linear operator. -/
theorem norm_weightedGreen_le {q p X : ℝ}
    (hq : 0 < q) (hqp : q < p) :
    ‖weightedGreen (X := X) hq hqp‖ ≤
      Real.exp ((p - q) * X) / (p ^ 2 - q ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (Real.exp_pos _).le (weightedGreen_gap_pos hq hqp).le)
  exact norm_weightedGreenBCF_le hq hqp

end GiantVortex.CHMO

end
