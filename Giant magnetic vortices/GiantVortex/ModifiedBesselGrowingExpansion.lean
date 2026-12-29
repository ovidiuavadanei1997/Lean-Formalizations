module

public import GiantVortex.ModifiedBesselIBounds
import GiantVortex.ModifiedBesselWronskian
import GiantVortex.ModifiedBesselRecessiveExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Quantitative leading terms for the growing order-zero and order-one
Bessel functions. A cosine integral controls the difference of the orders.
The exact Wronskian then transfers the recessive asymptotics to their sum. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

private theorem cos_gap_le_half_exp (x t : ℝ) :
    x * (Real.exp (x * Real.cos t) - Real.exp (x * Real.cos t) * Real.cos t) ≤
      2 * Real.exp (x / 2) * Real.exp (x / 2 * Real.cos t) := by
  let a := x / 2 * (1 - Real.cos t)
  calc
    _ = 2 * Real.exp (x * Real.cos t) * a := by dsimp only [a]; ring
    _ ≤ 2 * Real.exp (x * Real.cos t) * Real.exp a :=
      mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one)
        (Real.add_one_le_exp a)) (by positivity)
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      exact congrArg (fun z => 2 * Real.exp z) (by dsimp only [a]; ring)

/-- The gap of the two literal cosine integrals gains a factor of the inverse
argument. The estimate on its right uses the zeroth order at half argument. -/
theorem I_order_gap (x : ℝ) :
    0 ≤ I 0 x - I 1 x ∧ x * (I 0 x - I 1 x) ≤ 2 * Real.exp (x / 2) * I 0 (x / 2) := by
  let f : ℝ → ℝ := fun t => Real.exp (x * Real.cos t)
  let g : ℝ → ℝ := fun t => f t - f t * Real.cos t
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := hf.sub (hf.mul Real.continuous_cos)
  have he : I 0 x - I 1 x = (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, g t := by
    simp only [I, Nat.cast_zero, Nat.cast_one, one_mul, zero_mul, Real.cos_zero, mul_one]
    rw [← mul_sub]
    exact congrArg (fun y : ℝ => (1 / Real.pi) * y)
      (intervalIntegral.integral_sub (hf.intervalIntegrable 0 Real.pi)
        ((hf.mul Real.continuous_cos).intervalIntegrable 0 Real.pi)).symm
  rw [he]
  refine ⟨mul_nonneg (one_div_pos.mpr Real.pi_pos).le
    (intervalIntegral.integral_nonneg Real.pi_pos.le (fun t _ =>
      sub_nonneg.mpr (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one t)))), ?_⟩
  have hcmp := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
    ((hg.const_mul x).intervalIntegrable 0 Real.pi)
    ((by fun_prop : Continuous (fun t : ℝ =>
      2 * Real.exp (x / 2) * Real.exp (x / 2 * Real.cos t))).intervalIntegrable 0 Real.pi)
    (fun t _ => cos_gap_le_half_exp x t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hcmp
  simp only [I, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  rw [mul_left_comm x, mul_left_comm (2 * Real.exp _)]
  exact mul_le_mul_of_nonneg_left hcmp (one_div_pos.mpr Real.pi_pos).le

private theorem leading_product {x : ℝ} (hx : 0 < x) :
    x * ((Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x)) *
      (2 * (Real.exp x / Real.sqrt (2 * Real.pi * x)))) = 1 := by
  have hs : Real.sqrt (2 * Real.pi * x) = 2 * x * Real.sqrt (Real.pi / (2 * x)) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [hs, Real.exp_neg]
  field_simp

/-- The sum of both growing orders is controlled by one Wronskian and two
relative recessive bounds. All arguments in this algebraic step are real. -/
private theorem sum_from_wronskian {x L D a b k₀ k₁ : ℝ} (hx : 4 ≤ x)
    (hL : 0 < L) (hD : 0 < D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : x * (k₀ * b + k₁ * a) = 1) (hp : x * (L * (2 * D)) = 1)
    (hk₀ : |k₀ - L| ≤ 2 / x * L) (hk₁ : |k₁ - L| ≤ 2 / x * L) :
    a + b ≤ 4 * D ∧ x * |a + b - 2 * D| ≤ 8 * D := by
  have hx0 : 0 < x := by linarith only [hx]
  have hev : k₀ * b + k₁ * a = L * (2 * D) :=
    mul_left_cancel₀ hx0.ne' (hw.trans hp.symm)
  have he : L * (a + b - 2 * D) = (L - k₀) * b + (L - k₁) * a := by
    linarith only [hev]
  have hs : x * |a + b - 2 * D| ≤ 2 * (a + b) := by
    apply (mul_le_mul_iff_right₀ hL).mp
    calc
      _ = x * |(L - k₀) * b + (L - k₁) * a| := by
        rw [← he, abs_mul, abs_of_pos hL, mul_left_comm]
      _ ≤ x * (|(L - k₀) * b| + |(L - k₁) * a|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hx0.le
      _ ≤ x * (2 / x * L * b + 2 / x * L * a) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, abs_sub_comm L k₀,
          abs_sub_comm L k₁]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right hk₀ hb) (mul_le_mul_of_nonneg_right hk₁ ha)) hx0.le
      _ = L * (2 * (a + b)) := by field_simp; ring
  have hsum : a + b ≤ 4 * D := by
    have hu := (mul_le_mul_of_nonneg_left (le_abs_self _) hx0.le).trans hs
    apply (mul_le_mul_iff_right₀ (show 0 < x - 2 by linarith only [hx])).mp
    linarith only [hu, mul_nonneg (sub_nonneg.mpr hx) hD.le]
  exact ⟨hsum, hs.trans (by linarith only [hsum])⟩

private theorem half_argument_growth {x : ℝ} (hx : 0 < x) :
    2 * Real.exp (x / 2) * (4 * (Real.exp (x / 2) / Real.sqrt (2 * Real.pi * (x / 2)))) ≤
      16 * (Real.exp x / Real.sqrt (2 * Real.pi * x)) := by
  have hs : Real.sqrt (2 * Real.pi * x) ≤ 2 * Real.sqrt (2 * Real.pi * (x / 2)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_pos Real.pi_pos hx]
  calc
    _ = 8 * Real.exp x / Real.sqrt (2 * Real.pi * (x / 2)) := by
      rw [show Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) by
        rw [← Real.exp_add, add_halves]]
      ring
    _ ≤ _ := by
      rw [← mul_div_assoc (16 : ℝ)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left hs (Real.exp_pos x).le]

private theorem order_sum (x : ℝ) (hx : 4 ≤ x) :
    let D := Real.exp x / Real.sqrt (2 * Real.pi * x)
    I 0 x + I 1 x ≤ 4 * D ∧ x * |I 0 x + I 1 x - 2 * D| ≤ 8 * D := by
  have hx0 : 0 < x := by linarith only [hx]
  have hk := K_gaussian_relative ⟨x, hx0⟩ (by exact le_trans (by norm_num : (2 : ℝ) ≤ 4) hx)
  exact sum_from_wronskian hx (by positivity) (by positivity) (I_zero_pos x).le
    (I_one_pos hx0).le (mul_K_I_wronskian_eq_one ⟨x, hx0⟩) (leading_product hx0) hk.1 hk.2

/-- The order-zero and order-one growing modes and their first derivatives
have the same leading coefficient, with a uniform quantitative error. -/
theorem I_gaussian_relative (x : ℝ) (hx : 8 ≤ x) (ν : Fin 2) :
    let L := Real.exp x / Real.sqrt (2 * Real.pi * x)
    |I ν.val x - L| + |deriv (I ν.val) x - L| ≤ 28 / x * L := by
  intro L
  have hx0 : 0 < x := by linarith only [hx]
  have hL : 0 < L := by positivity
  obtain ⟨hb, hs⟩ := order_sum x (by linarith only [hx])
  have hg : x * (I 0 x - I 1 x) ≤ 16 * L := by
    have hh := (order_sum (x / 2) (by linarith only [hx])).1
    have hhalf := (le_add_of_nonneg_right (I_one_pos (half_pos hx0)).le).trans hh
    exact (I_order_gap x).2.trans ((mul_le_mul_of_nonneg_left hhalf
      (by positivity : 0 ≤ 2 * Real.exp (x / 2))).trans (half_argument_growth hx0))
  have hg0 := mul_nonneg hx0.le (I_order_gap x).1
  have hsp := (mul_le_mul_of_nonneg_left (le_abs_self _) hx0.le).trans hs
  have hsn := (mul_le_mul_of_nonneg_left (neg_le_abs _) hx0.le).trans hs
  have hzero : x * |I 0 x - L| ≤ 12 * L := by
    rw [← abs_of_pos hx0, ← abs_mul, abs_of_pos hx0]
    exact abs_le.mpr ⟨by linarith only [hsp, hsn, hg, hg0, hL],
      by linarith only [hsp, hsn, hg, hg0, hL]⟩
  have hone : x * |I 1 x - L| ≤ 12 * L := by
    rw [← abs_of_pos hx0, ← abs_mul, abs_of_pos hx0]
    exact abs_le.mpr ⟨by linarith only [hsp, hsn, hg, hg0, hL],
      by linarith only [hsp, hsn, hg, hg0, hL]⟩
  have hd : x * |deriv (I 1) x - L| ≤ 16 * L := by
    have hode := I_one_add_mul_deriv_I_one x
    have h0 := I_zero_pos x
    have h1 := I_one_pos hx0
    have hu := (mul_le_mul_of_nonneg_left (le_abs_self _) hx0.le).trans hzero
    have hl := (mul_le_mul_of_nonneg_left (neg_le_abs _) hx0.le).trans hzero
    rw [← abs_of_pos hx0, ← abs_mul, abs_of_pos hx0]
    exact abs_le.mpr ⟨by linarith only [hode, hb, h0, hl],
      by linarith only [hode, h1, hu, hL]⟩
  apply (mul_le_mul_iff_right₀ hx0).mp
  rw [mul_add, show x * (28 / x * L) = 28 * L by field_simp]
  fin_cases ν
  · change x * |I 0 x - L| + x * |deriv (I 0) x - L| ≤ 28 * L
    rw [(hasDerivAt_I_zero x).deriv]
    linarith only [hzero, hone, hL]
  · change x * |I 1 x - L| + x * |deriv (I 1) x - L| ≤ 28 * L
    linarith only [hone, hd]

end GiantVortex.ModifiedBessel
end
