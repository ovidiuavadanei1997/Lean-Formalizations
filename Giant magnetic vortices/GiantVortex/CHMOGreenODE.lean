module

public import GiantVortex.CHMOWeightedGreen
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Differential equation and left limits for the actual Green integral

The forcing is the literal exponential times the continuous clamp extension.
The two convergent exponential primitives give its Green response and its
derivative. These are auxiliary linear solutions, without any nonlinear
interface existence assertion.
-/

public section

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction Topology ContDiff

namespace GiantVortex.CHMO

/-- The explicit extended forcing used by the weighted Green operator. -/
@[expose] noncomputable def greenForcing (p X : ℝ) (h : Iic X →ᵇ ℝ) (x : ℝ) : ℝ :=
  Real.exp (p * x) * extendLeft X h x

theorem continuous_greenForcing (p X : ℝ) (h : Iic X →ᵇ ℝ) :
    Continuous (greenForcing p X h) := by
  unfold greenForcing
  fun_prop

/-- On the original half-line the forcing evaluates the given input exactly. -/
theorem greenForcing_apply (p X : ℝ) (h : Iic X →ᵇ ℝ) (x : Iic X) :
    greenForcing p X h (x : ℝ) = Real.exp (p * (x : ℝ)) * h x := by
  rw [greenForcing, extendLeft_apply_of_le X h (x : ℝ) x.property]

/-- The exponential primitives genuinely converge at every real endpoint. -/
theorem integrableOn_greenPrimitive {r p X : ℝ} (hpr : 0 < p + r)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (r * t) * greenForcing p X h t) (Iic x) := by
  exact integrableOn_exp_mul_of_bound hpr (norm_nonneg h)
    (continuous_greenForcing p X h).aestronglyMeasurable
    (fun t _ => exp_extendLeft_abs_le p X h t)

/-- An actual convergent weighted primitive; the rate condition is explicit. -/
@[expose] noncomputable def greenPrimitive {r p X : ℝ} (_hpr : 0 < p + r)
    (h : Iic X →ᵇ ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ in Iic x, Real.exp (r * t) * greenForcing p X h t

private theorem hasDerivAt_Iic_primitive {g : ℝ → ℝ} (hg : Continuous g)
    (hint : ∀ x, IntegrableOn g (Iic x)) (x : ℝ) :
    HasDerivAt (fun y => ∫ t : ℝ in Iic y, g t) (g x) x := by
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl : IntervalIntegrable g volume x x)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add
      (∫ t : ℝ in Iic x, g t)
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun y => by
    have he := intervalIntegral.integral_Iic_sub_Iic (hint x) (hint y)
    linarith

/-- FTC for the convergent exponential primitive, with no assumed tail
integrability premise. -/
theorem hasDerivAt_greenPrimitive {r p X : ℝ} (hpr : 0 < p + r)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    HasDerivAt (greenPrimitive hpr h)
      (Real.exp (r * x) * greenForcing p X h x) x := by
  apply hasDerivAt_Iic_primitive
  · exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (r * t))).mul
      (continuous_greenForcing p X h)
  · exact integrableOn_greenPrimitive hpr h

/-- The unnormalized Green response, defined by the actual kernel integral. -/
@[expose] noncomputable def greenResponse {q p X : ℝ} (_hq : 0 < q) (_hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ in Iic x, Real.sinh (q * (x - t)) / q * greenForcing p X h t

/-- Convergence of the actual kernel integral holds globally, including
endpoints beyond the original half-line where the extension is constant. -/
theorem integrableOn_greenResponse {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    IntegrableOn (fun t => Real.sinh (q * (x - t)) / q * greenForcing p X h t)
      (Iic x) := by
  exact integrableOn_left_kernel_mul_of_bound hq hqp (norm_nonneg h)
    (continuous_greenForcing p X h).aestronglyMeasurable
    (fun t _ => exp_extendLeft_abs_le p X h t)

/-- The plus combination of the two convergent primitives. -/
@[expose] noncomputable def greenVelocity {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) : ℝ :=
  (Real.exp (q * x) * greenPrimitive (by linarith : 0 < p + -q) h x +
    Real.exp (-q * x) * greenPrimitive (by linarith : 0 < p + q) h x) / 2

/-- The kernel integral equals its two-primitive representation. -/
theorem greenResponse_split {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    greenResponse hq hqp h x =
      (Real.exp (q * x) * greenPrimitive (by linarith : 0 < p + -q) h x -
        Real.exp (-q * x) * greenPrimitive (by linarith : 0 < p + q) h x) / (2 * q) := by
  have hm := (integrableOn_greenPrimitive (by linarith : 0 < p + -q) h x).const_mul
    (Real.exp (q * x))
  have hp := (integrableOn_greenPrimitive (by linarith : 0 < p + q) h x).const_mul
    (Real.exp (-q * x))
  unfold greenResponse greenPrimitive
  simp_rw [left_kernel_mul_split hq]
  rw [integral_div, integral_sub hm hp, integral_const_mul, integral_const_mul]

/-- The companion positive kernel has the plus primitive representation. -/
theorem left_cosh_mul_split (q x t v : ℝ) :
    Real.cosh (q * (x - t)) * v =
      (Real.exp (q * x) * (Real.exp (-q * t) * v) +
        Real.exp (-q * x) * (Real.exp (q * t) * v)) / 2 := by
  have hm : Real.exp (q * (x - t)) = Real.exp (q * x) * Real.exp (-q * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp : Real.exp (-(q * (x - t))) = Real.exp (-q * x) * Real.exp (q * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.cosh_eq, hm, hp]
  ring

/-- The cosh response also genuinely converges at every endpoint. -/
theorem integrableOn_greenVelocity_integrand {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    IntegrableOn (fun t => Real.cosh (q * (x - t)) * greenForcing p X h t)
      (Iic x) := by
  have hm := (integrableOn_greenPrimitive (by linarith : 0 < p + -q) h x).const_mul
    (Real.exp (q * x))
  have hp := (integrableOn_greenPrimitive (by linarith : 0 < p + q) h x).const_mul
    (Real.exp (-q * x))
  simpa only [IntegrableOn, left_cosh_mul_split, Pi.add_apply] using (hm.add hp).div_const 2

/-- The actual derivative is a cosh integral, exposing its positive kernel. -/
theorem greenVelocity_eq_integral_cosh {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    greenVelocity hq hqp h x =
      ∫ t : ℝ in Iic x, Real.cosh (q * (x - t)) * greenForcing p X h t := by
  have hm := (integrableOn_greenPrimitive (by linarith : 0 < p + -q) h x).const_mul
    (Real.exp (q * x))
  have hp := (integrableOn_greenPrimitive (by linarith : 0 < p + q) h x).const_mul
    (Real.exp (-q * x))
  unfold greenVelocity greenPrimitive
  simp_rw [left_cosh_mul_split]
  rw [integral_div, integral_add hm hp, integral_const_mul, integral_const_mul]

/-- Differentiating the actual Green response gives the plus primitive. -/
theorem hasDerivAt_greenResponse {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    HasDerivAt (greenResponse hq hqp h) (greenVelocity hq hqp h x) x := by
  have hm := hasDerivAt_greenPrimitive (by linarith : 0 < p + -q) h x
  have hp := hasDerivAt_greenPrimitive (by linarith : 0 < p + q) h x
  have hep : HasDerivAt (fun y : ℝ => Real.exp (q * y)) (Real.exp (q * x) * q) x := by
    simpa using ((hasDerivAt_id x).const_mul q).exp
  have hem : HasDerivAt (fun y : ℝ => Real.exp (-q * y)) (Real.exp (-q * x) * -q) x := by
    simpa using ((hasDerivAt_id x).const_mul (-q)).exp
  have hd := ((hep.mul hm).sub (hem.mul hp)).div_const (2 * q)
  have hfun : greenResponse hq hqp h = fun y =>
      (Real.exp (q * y) * greenPrimitive (by linarith : 0 < p + -q) h y -
        Real.exp (-q * y) * greenPrimitive (by linarith : 0 < p + q) h y) / (2 * q) :=
    funext (greenResponse_split hq hqp h)
  rw [hfun]
  convert hd using 1
  unfold greenVelocity
  field_simp [ne_of_gt hq]
  ring

/-- The derivative satisfies the literal inhomogeneous second-order equation. -/
theorem hasDerivAt_greenVelocity {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    HasDerivAt (greenVelocity hq hqp h)
      (q ^ 2 * greenResponse hq hqp h x + greenForcing p X h x) x := by
  have hm := hasDerivAt_greenPrimitive (by linarith : 0 < p + -q) h x
  have hp := hasDerivAt_greenPrimitive (by linarith : 0 < p + q) h x
  have hep : HasDerivAt (fun y : ℝ => Real.exp (q * y)) (Real.exp (q * x) * q) x := by
    simpa using ((hasDerivAt_id x).const_mul q).exp
  have hem : HasDerivAt (fun y : ℝ => Real.exp (-q * y)) (Real.exp (-q * x) * -q) x := by
    simpa using ((hasDerivAt_id x).const_mul (-q)).exp
  have hd := ((hep.mul hm).add (hem.mul hp)).div_const 2
  have he : Real.exp (q * x) * Real.exp (-q * x) = 1 := by
    rw [← Real.exp_add]
    have hz : q * x + -q * x = 0 := by ring
    rw [hz, Real.exp_zero]
  change HasDerivAt (fun y =>
    (Real.exp (q * y) * greenPrimitive (by linarith : 0 < p + -q) h y +
      Real.exp (-q * y) * greenPrimitive (by linarith : 0 < p + q) h y) / 2) _ x
  convert hd using 1
  rw [greenResponse_split hq hqp]
  field_simp [ne_of_gt hq]
  simp only [neg_mul] at he
  linear_combination -(2 * greenForcing p X h x) * he

/-- The second derivative of the literal integral satisfies the forced ODE. -/
theorem greenResponse_ode {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    deriv (deriv (greenResponse hq hqp h)) x =
      q ^ 2 * greenResponse hq hqp h x + greenForcing p X h x := by
  have hd : deriv (greenResponse hq hqp h) = greenVelocity hq hqp h :=
    funext fun y => (hasDerivAt_greenResponse hq hqp h y).deriv
  rw [hd]
  exact (hasDerivAt_greenVelocity hq hqp h x).deriv

/-- The actual response has two continuous derivatives even when the clamp
input is only continuous. -/
theorem contDiff_two_greenResponse {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) : ContDiff ℝ 2 (greenResponse hq hqp h) := by
  have hV : Differentiable ℝ (greenResponse hq hqp h) :=
    fun x => (hasDerivAt_greenResponse hq hqp h x).differentiableAt
  have hD : Differentiable ℝ (greenVelocity hq hqp h) :=
    fun x => (hasDerivAt_greenVelocity hq hqp h x).differentiableAt
  have hdV : deriv (greenResponse hq hqp h) = greenVelocity hq hqp h :=
    funext fun x => (hasDerivAt_greenResponse hq hqp h x).deriv
  have hdD : deriv (greenVelocity hq hqp h) =
      fun x => q ^ 2 * greenResponse hq hqp h x + greenForcing p X h x :=
    funext fun x => (hasDerivAt_greenVelocity hq hqp h x).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hV, by simp, ?_⟩
  rw [hdV, contDiff_one_iff_deriv]
  refine ⟨hD, ?_⟩
  rw [hdD]
  exact (continuous_const.mul hV.continuous).add (continuous_greenForcing p X h)

/-- The sharp global response bound follows from the proved kernel comparison. -/
theorem abs_greenResponse_le {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    |greenResponse hq hqp h x| ≤ ‖h‖ * Real.exp (p * x) / (p ^ 2 - q ^ 2) := by
  exact abs_integral_left_kernel_mul_le hq hqp (norm_nonneg h)
    (continuous_greenForcing p X h).aestronglyMeasurable
    (fun t _ => exp_extendLeft_abs_le p X h t)

/-- Quantitative bound for each of the two actual weighted primitives. -/
theorem abs_greenPrimitive_le {r p X : ℝ} (hpr : 0 < p + r)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    |greenPrimitive hpr h x| ≤ ‖h‖ * Real.exp ((p + r) * x) / (p + r) := by
  have hint := integrableOn_greenPrimitive hpr h x
  have hdom : IntegrableOn (fun t : ℝ => ‖h‖ * Real.exp ((p + r) * t)) (Iic x) := by
    simpa only [IntegrableOn] using (integrableOn_exp_mul_Iic hpr x).const_mul ‖h‖
  have hb (t : ℝ) : ‖Real.exp (r * t) * greenForcing p X h t‖ ≤
      ‖h‖ * Real.exp ((p + r) * t) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (r * t) * |greenForcing p X h t| ≤
          Real.exp (r * t) * (‖h‖ * Real.exp (p * t)) :=
        mul_le_mul_of_nonneg_left (exp_extendLeft_abs_le p X h t) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  calc
    |greenPrimitive hpr h x| = ‖greenPrimitive hpr h x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t : ℝ in Iic x, ‖Real.exp (r * t) * greenForcing p X h t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Iic x, ‖h‖ * Real.exp ((p + r) * t) :=
      setIntegral_mono_on hint.norm hdom measurableSet_Iic (fun t _ => hb t)
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Iic hpr]
      exact (mul_div_assoc _ _ _).symm

/-- The derivative has the sharp companion bound, with coefficient `p`. -/
theorem abs_greenVelocity_le {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    |greenVelocity hq hqp h x| ≤ p * ‖h‖ * Real.exp (p * x) / (p ^ 2 - q ^ 2) := by
  have hm := abs_greenPrimitive_le (by linarith : 0 < p + -q) h x
  have hp := abs_greenPrimitive_le (by linarith : 0 < p + q) h x
  have hem : Real.exp (q * x) * Real.exp ((p + -q) * x) = Real.exp (p * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hep : Real.exp (-q * x) * Real.exp ((p + q) * x) = Real.exp (p * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold greenVelocity
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    |Real.exp (q * x) * greenPrimitive (by linarith : 0 < p + -q) h x +
        Real.exp (-q * x) * greenPrimitive (by linarith : 0 < p + q) h x| / 2 ≤
      (Real.exp (q * x) * |greenPrimitive (by linarith : 0 < p + -q) h x| +
        Real.exp (-q * x) * |greenPrimitive (by linarith : 0 < p + q) h x|) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using abs_add_le
        (Real.exp (q * x) * greenPrimitive (by linarith : 0 < p + -q) h x)
        (Real.exp (-q * x) * greenPrimitive (by linarith : 0 < p + q) h x)
    _ ≤ (Real.exp (q * x) * (‖h‖ * Real.exp ((p + -q) * x) / (p + -q)) +
        Real.exp (-q * x) * (‖h‖ * Real.exp ((p + q) * x) / (p + q))) / 2 :=
      div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)) (by norm_num)
    _ = _ := by
      rw [← mul_div_assoc, ← mul_div_assoc, mul_left_comm (Real.exp (q * x)), hem,
        mul_left_comm (Real.exp (-q * x)), hep]
      field_simp [ne_of_gt (show 0 < p + -q by linarith),
        ne_of_gt (show 0 < p + q by linarith), ne_of_gt (weightedGreen_gap_pos hq hqp)]
      ring

private theorem exp_normalize (q p x : ℝ) :
    Real.exp (-q * x) * Real.exp (p * x) = Real.exp ((p - q) * x) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Normalized response estimate, valid at every real endpoint. -/
theorem norm_normalized_greenResponse_le {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    ‖Real.exp (-q * x) * greenResponse hq hqp h x‖ ≤
      ‖h‖ / (p ^ 2 - q ^ 2) * Real.exp ((p - q) * x) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-q * x) * |greenResponse hq hqp h x| ≤
      Real.exp (-q * x) * (‖h‖ * Real.exp (p * x) / (p ^ 2 - q ^ 2)) :=
      mul_le_mul_of_nonneg_left (abs_greenResponse_le hq hqp h x) (Real.exp_pos _).le
    _ = _ := by rw [← mul_div_assoc, mul_left_comm, exp_normalize]; ring

/-- Normalized derivative estimate with the same positive decay gap. -/
theorem norm_normalized_greenVelocity_le {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : ℝ) :
    ‖Real.exp (-q * x) * greenVelocity hq hqp h x‖ ≤
      (p * ‖h‖) / (p ^ 2 - q ^ 2) * Real.exp ((p - q) * x) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-q * x) * |greenVelocity hq hqp h x| ≤
      Real.exp (-q * x) * (p * ‖h‖ * Real.exp (p * x) / (p ^ 2 - q ^ 2)) :=
      mul_le_mul_of_nonneg_left (abs_greenVelocity_le hq hqp h x) (Real.exp_pos _).le
    _ = _ := by rw [← mul_div_assoc, mul_left_comm, exp_normalize]; ring

/-- The normalized Green response vanishes at the actual left endpoint. -/
theorem tendsto_normalized_greenResponse_atBot {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) :
    Tendsto (fun x => Real.exp (-q * x) * greenResponse hq hqp h x) atBot (𝓝 0) := by
  apply squeeze_zero_norm (norm_normalized_greenResponse_le hq hqp h)
  have he := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_pos (sub_pos.mpr hqp)).2 tendsto_id)
  simpa only [Function.comp_apply, id_eq, mul_zero] using
    he.const_mul (‖h‖ / (p ^ 2 - q ^ 2))

/-- Its normalized derivative has the same left decay. -/
theorem tendsto_normalized_greenVelocity_atBot {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) :
    Tendsto (fun x => Real.exp (-q * x) * greenVelocity hq hqp h x) atBot (𝓝 0) := by
  apply squeeze_zero_norm (norm_normalized_greenVelocity_le hq hqp h)
  have he := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_pos (sub_pos.mpr hqp)).2 tendsto_id)
  simpa only [Function.comp_apply, id_eq, mul_zero] using
    he.const_mul ((p * ‖h‖) / (p ^ 2 - q ^ 2))

/-- The bounded continuous operator is precisely the normalized actual
response on the source half-line. -/
theorem weightedGreen_eq_normalized_greenResponse {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (h : Iic X →ᵇ ℝ) (x : Iic X) :
    weightedGreen hq hqp h x = Real.exp (-q * (x : ℝ)) *
      greenResponse hq hqp h (x : ℝ) := rfl

end GiantVortex.CHMO

end
