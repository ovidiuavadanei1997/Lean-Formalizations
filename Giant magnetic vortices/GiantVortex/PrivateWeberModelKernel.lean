module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Elementary finite-interval Weber model kernel on an actual negative tail. -/

public section

open Real Set MeasureTheory

namespace GiantVortex.PrivateWeberModelKernel

@[expose] noncomputable def weight (ν s : ℝ) : ℝ :=
  (-s) ^ ((ν - 1) / 2) * exp (-(s ^ 2) / 4)

@[expose] noncomputable def inverseSquare (ν s : ℝ) : ℝ := (weight ν s ^ 2)⁻¹

@[expose] noncomputable def primitive (ν s : ℝ) : ℝ :=
  -(exp (s ^ 2 / 2) * (-s) ^ (-ν))

@[expose] noncomputable def slope (ν s : ℝ) : ℝ :=
  inverseSquare ν s * (1 - ν / s ^ 2)

@[expose] noncomputable def kernel (ν x t : ℝ) : ℝ :=
  weight ν t ^ 2 * ∫ s : ℝ in Icc t x, inverseSquare ν s

theorem weight_pos (ν : ℝ) {s : ℝ} (hs : s < 0) : 0 < weight ν s :=
  mul_pos (rpow_pos_of_pos (neg_pos.mpr hs) _) (exp_pos _)

theorem weight_continuousAt (ν : ℝ) {s : ℝ} (hs : s < 0) :
    ContinuousAt (weight ν) s := by
  exact (continuousAt_id.neg.rpow_const (Or.inl (neg_pos.mpr hs).ne')).mul (by fun_prop)

theorem weight_square (ν : ℝ) {s : ℝ} (hs : s < 0) :
    weight ν s ^ 2 = (-s) ^ (ν - 1) * exp (-(s ^ 2) / 2) := by
  have hbase : 0 < -s := neg_pos.mpr hs
  have hp : ((-s) ^ ((ν - 1) / 2)) ^ 2 = (-s) ^ (ν - 1) := by
    calc
      ((-s) ^ ((ν - 1) / 2)) ^ 2 = (-s) ^ (((ν - 1) / 2) * (2 : ℝ)) := by
        rw [rpow_mul hbase.le, rpow_two]
      _ = (-s) ^ (ν - 1) := by congr 1; ring
  have he : exp (-(s ^ 2) / 4) ^ 2 = exp (-(s ^ 2) / 2) := by
    rw [pow_two, ← exp_add]
    congr 1
    ring
  dsimp only [weight]
  rw [mul_pow, hp, he]

theorem inverseSquare_eq (ν : ℝ) {s : ℝ} (hs : s < 0) :
    inverseSquare ν s = exp (s ^ 2 / 2) * (-s) ^ (1 - ν) := by
  dsimp only [inverseSquare]
  rw [weight_square ν hs, mul_inv_rev, ← rpow_neg (neg_pos.mpr hs).le, ← exp_neg]
  rw [show -(-(s ^ 2) / 2) = s ^ 2 / 2 by ring,
    show -(ν - 1) = 1 - ν by ring]

theorem inverseSquare_pos (ν : ℝ) {s : ℝ} (hs : s < 0) :
    0 < inverseSquare ν s := by
  exact inv_pos.mpr (sq_pos_of_pos (weight_pos ν hs))

theorem inverseSquare_continuousAt (ν : ℝ) {s : ℝ} (hs : s < 0) :
    ContinuousAt (inverseSquare ν) s := by
  exact ((weight_continuousAt ν hs).pow 2).inv₀ (pow_ne_zero 2 (weight_pos ν hs).ne')

theorem primitive_neg (ν : ℝ) {s : ℝ} (hs : s < 0) : primitive ν s < 0 := by
  exact neg_neg_of_pos (mul_pos (exp_pos _) (rpow_pos_of_pos (neg_pos.mpr hs) _))

theorem weight_times_neg_primitive (ν : ℝ) {s : ℝ} (hs : s < 0) :
    weight ν s ^ 2 * (-primitive ν s) = 1 / |s| := by
  have hbase : 0 < -s := neg_pos.mpr hs
  have hp : (-s) ^ (ν - 1) * (-s) ^ (-ν) = (-s) ^ (-1 : ℝ) := by
    rw [← rpow_add hbase]
    congr 1
    ring
  have he : exp (-(s ^ 2) / 2) * exp (s ^ 2 / 2) = 1 := by
    rw [← exp_add]
    convert exp_zero using 1; ring
  rw [weight_square ν hs]
  dsimp only [primitive]
  rw [neg_neg]
  calc
    ((-s) ^ (ν - 1) * exp (-(s ^ 2) / 2)) *
        (exp (s ^ 2 / 2) * (-s) ^ (-ν)) =
        ((-s) ^ (ν - 1) * (-s) ^ (-ν)) *
          (exp (-(s ^ 2) / 2) * exp (s ^ 2 / 2)) := by ring
    _ = 1 / |s| := by rw [hp, he, mul_one, rpow_neg_one, one_div, abs_of_neg hs]

theorem primitive_hasDerivAt (ν : ℝ) {s : ℝ} (hs : s < 0) :
    HasDerivAt (primitive ν) (slope ν s) s := by
  have hbase : 0 < -s := neg_pos.mpr hs
  have hExp : HasDerivAt (fun y : ℝ => exp (y ^ 2 / 2)) (exp (s ^ 2 / 2) * s) s := by
    convert ((hasDerivAt_pow 2 s).div_const 2).exp using 1; norm_num
  have hPow : HasDerivAt (fun y : ℝ => (-y) ^ (-ν)) (ν * (-s) ^ (-ν - 1)) s := by
    convert (hasDerivAt_neg' s).rpow_const (p := -ν) (Or.inl hbase.ne') using 1
    ring
  have hd := (hExp.mul hPow).neg
  have hraw : HasDerivAt (primitive ν)
      (-((exp (s ^ 2 / 2) * s) * (-s) ^ (-ν) +
        exp (s ^ 2 / 2) * (ν * (-s) ^ (-ν - 1)))) s := by
    apply hd.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y => by
      simp only [primitive, Pi.neg_apply, Pi.mul_apply])
  have hp1 : (-s) ^ (-ν) = (-s) ^ (1 - ν) / (-s) := by
    calc
      (-s) ^ (-ν) = (-s) ^ ((1 - ν) - 1) := by congr 1; ring
      _ = (-s) ^ (1 - ν) / (-s) := rpow_sub_one hbase.ne' (1 - ν)
  have hp2 : (-s) ^ (-ν - 1) = (-s) ^ (1 - ν) / (-s) ^ 2 := by
    calc
      (-s) ^ (-ν - 1) = (-s) ^ ((1 - ν) - 2) := by congr 1; ring
      _ = (-s) ^ (1 - ν) / (-s) ^ 2 := by rw [rpow_sub hbase, rpow_two]
  have hvalue : -((exp (s ^ 2 / 2) * s) * (-s) ^ (-ν) +
      exp (s ^ 2 / 2) * (ν * (-s) ^ (-ν - 1))) = slope ν s := by
    dsimp only [slope]
    rw [inverseSquare_eq ν hs, hp1, hp2]
    field_simp [hbase.ne', hs.ne]
    ring
  exact hvalue ▸ hraw

theorem slope_continuousAt (ν : ℝ) {s : ℝ} (hs : s < 0) :
    ContinuousAt (slope ν) s := by
  exact (inverseSquare_continuousAt ν hs).mul
    (continuousAt_const.sub (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hs.ne)))

theorem inverseSquare_integrableOn (ν : ℝ) {t x : ℝ} (hx : x < 0) :
    IntegrableOn (inverseSquare ν) (Icc t x) := by
  apply ContinuousOn.integrableOn_Icc
  intro s hs
  exact (inverseSquare_continuousAt ν (hs.2.trans_lt hx)).continuousWithinAt

theorem slope_integrableOn (ν : ℝ) {t x : ℝ} (hx : x < 0) :
    IntegrableOn (slope ν) (Icc t x) := by
  apply ContinuousOn.integrableOn_Icc
  intro s hs
  exact (slope_continuousAt ν (hs.2.trans_lt hx)).continuousWithinAt

theorem primitive_increment (ν : ℝ) {t x : ℝ} (htx : t ≤ x) (hx : x < 0) :
    (∫ s : ℝ in Icc t x, slope ν s) = primitive ν x - primitive ν t := by
  have hcont : ContinuousOn (primitive ν) (Icc t x) := by
    intro s hs
    exact (primitive_hasDerivAt ν (hs.2.trans_lt hx)).continuousAt.continuousWithinAt
  have hslope : ContinuousOn (slope ν) (Icc t x) := by
    intro s hs
    exact (slope_continuousAt ν (hs.2.trans_lt hx)).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htx hcont
    (fun s hs => primitive_hasDerivAt ν (hs.2.le.trans_lt hx))
    (hslope.intervalIntegrable_of_Icc htx)
  rw [intervalIntegral.integral_of_le htx, ← integral_Icc_eq_integral_Ioc] at hFTC
  exact hFTC

theorem slope_comparison {ν X s : ℝ} (hν : 0 < ν) (hX : 1 ≤ X)
    (hcut : 2 * ν ≤ X ^ 2) (hs : s ≤ -X) :
    inverseSquare ν s / 2 ≤ slope ν s ∧ slope ν s ≤ inverseSquare ν s := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hsneg : s < 0 := hs.trans_lt (neg_neg_of_pos hXpos)
  have hsq : 0 < s ^ 2 := sq_pos_of_ne_zero hsneg.ne
  have hsqle : X ^ 2 ≤ s ^ 2 := by
    have hbase : X ≤ -s := by linarith only [hs]
    simpa only [neg_sq] using (sq_le_sq₀ hXpos.le (neg_pos.mpr hsneg).le).2 hbase
  have hdiv : ν / s ^ 2 ≤ (1 / 2 : ℝ) := (div_le_iff₀ hsq).2 (by
    nlinarith only [hcut, hsqle])
  have hdivnonneg : 0 ≤ ν / s ^ 2 := div_nonneg hν.le hsq.le
  have hinv : 0 ≤ inverseSquare ν s := (inverseSquare_pos ν hsneg).le
  dsimp only [slope]
  constructor
  · have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - ν / s ^ 2 by linarith) hinv
    linarith only [this]
  · exact (mul_le_mul_of_nonneg_left (show 1 - ν / s ^ 2 ≤ 1 by linarith) hinv).trans_eq (mul_one _)

theorem finite_integral_comparison {ν X t x : ℝ} (hν : 0 < ν) (hX : 1 ≤ X)
    (hcut : 2 * ν ≤ X ^ 2) (htx : t ≤ x) (hx : x ≤ -X) :
    0 ≤ (∫ s : ℝ in Icc t x, inverseSquare ν s) ∧
      (∫ s : ℝ in Icc t x, inverseSquare ν s) ≤
        2 * (primitive ν x - primitive ν t) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hxneg : x < 0 := hx.trans_lt (neg_neg_of_pos hXpos)
  constructor
  · apply setIntegral_nonneg measurableSet_Icc
    intro s hs
    exact (inverseSquare_pos ν (hs.2.trans_lt hxneg)).le
  · have hcompare := setIntegral_mono_on (inverseSquare_integrableOn ν (t := t) hxneg)
      ((slope_integrableOn ν (t := t) hxneg).const_mul 2) measurableSet_Icc (by
        intro s hs
        have hpoint := (slope_comparison hν hX hcut (hs.2.trans hx)).1
        linarith only [hpoint])
    rw [integral_const_mul, primitive_increment ν htx hxneg] at hcompare
    exact hcompare

theorem primitive_increment_nonneg {ν X t x : ℝ} (hν : 0 < ν) (hX : 1 ≤ X)
    (hcut : 2 * ν ≤ X ^ 2) (htx : t ≤ x) (hx : x ≤ -X) :
    0 ≤ primitive ν x - primitive ν t := by
  have hcompare := finite_integral_comparison hν hX hcut htx hx
  linarith only [hcompare.1, hcompare.2]

theorem kernel_diagonal (ν t : ℝ) : kernel ν t t = 0 := by
  simp [kernel]

theorem kernel_bounds {ν X t x : ℝ} (hν : 0 < ν) (hX : 1 ≤ X)
    (hcut : 2 * ν ≤ X ^ 2) (htx : t ≤ x) (hx : x ≤ -X) :
    0 ≤ kernel ν x t ∧ kernel ν x t ≤ 2 / |t| := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hxneg : x < 0 := hx.trans_lt (neg_neg_of_pos hXpos)
  have htneg : t < 0 := htx.trans_lt hxneg
  have hcompare := finite_integral_comparison hν hX hcut htx hx
  refine ⟨mul_nonneg (sq_nonneg _) hcompare.1, ?_⟩
  calc
    kernel ν x t ≤ weight ν t ^ 2 * (2 * (primitive ν x - primitive ν t)) :=
      mul_le_mul_of_nonneg_left hcompare.2 (sq_nonneg _)
    _ ≤ weight ν t ^ 2 * (2 * (-primitive ν t)) :=
      mul_le_mul_of_nonneg_left (by linarith only [(primitive_neg ν hxneg).le]) (sq_nonneg _)
    _ = 2 / |t| := by
      calc
        weight ν t ^ 2 * (2 * (-primitive ν t)) = 2 * (weight ν t ^ 2 * (-primitive ν t)) := by ring
        _ = 2 / |t| := by rw [weight_times_neg_primitive ν htneg]; ring

theorem uniform_kernel_bounds (νlo νhi X : ℝ) (hνlo : 0 < νlo) (hX : 1 ≤ X)
    (hcut : 2 * νhi ≤ X ^ 2) :
    ∀ ν ∈ Icc νlo νhi, ∀ t x : ℝ, t ≤ x → x ≤ -X →
      0 ≤ kernel ν x t ∧ kernel ν x t ≤ 2 / |t| := by
  intro ν hν t x htx hx
  exact kernel_bounds (hνlo.trans_le hν.1) hX (by linarith only [hν.2, hcut]) htx hx

end GiantVortex.PrivateWeberModelKernel

end
