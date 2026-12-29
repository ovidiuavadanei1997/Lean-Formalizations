module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Filter
namespace GiantVortex.Shape

private theorem weber_ratio_eq {A C p b s y r : ℝ} (hC : 0 < C) (hy : 0 < |y|) :
    A * |y| ^ ((p - 1) / 2) * Real.exp (-b * y ^ 2 / 2) * (1 + r) /
        (C * |y| ^ ((s - 1) / 2) * Real.exp (-s * y ^ 2 / 2)) =
      A / C * Real.exp (((p - s) * Real.log |y| - (b - s) * y ^ 2) / 2) * (1 + r) :=
  calc
    _ = A / C * (|y| ^ ((p - 1) / 2) / |y| ^ ((s - 1) / 2) *
          (Real.exp (-b * y ^ 2 / 2) / Real.exp (-s * y ^ 2 / 2))) * (1 + r) := by
      field_simp
    _ = _ := by
      rw [← Real.rpow_sub hy, Real.rpow_def_of_pos hy, ← Real.exp_sub, ← Real.exp_add,
        show Real.log |y| * ((p - 1) / 2 - (s - 1) / 2) + (-b * y ^ 2 / 2 - -s * y ^ 2 / 2) =
          ((p - s) * Real.log |y| - (b - s) * y ^ 2) / 2 by ring]

private theorem weber_product_near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a r p g : ℝ, |a - 1| ≤ δ → |r| ≤ δ → |p| ≤ δ → |g| ≤ δ →
      |a * Real.exp ((p - g) / 2) * (1 + r) - 1| ≤ ε :=
  let f : ℝ × ℝ × ℝ × ℝ → ℝ :=
    fun z => z.1 * Real.exp ((z.2.2.1 - z.2.2.2) / 2) * (1 + z.2.1)
  have hc : Continuous f := by fun_prop
  have hf : f (1, 0, 0, 0) = 1 := by
    simp only [f, sub_zero, zero_div, Real.exp_zero, add_zero, one_mul]
  match (Metric.continuousAt_iff (a := (1, 0, 0, 0))).mp hc.continuousAt ε hε with
  | ⟨d, hd, hnear⟩ =>
    ⟨d / 2, half_pos hd, fun a r p g ha hr hp hg =>
      have hdist : dist (a, r, p, g) ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) < d := by
        simpa only [Prod.dist_eq, Real.dist_eq, sub_zero] using
          (max_le ha (max_le hr (max_le hp hg))).trans_lt (half_lt_self hd)
      by simpa only [hf, Real.dist_eq] using (hnear hdist).le⟩

private theorem weber_power_coef_le {β b : ℝ} (hβ : 0 < β)
    (hb : |b - Real.sqrt β| ≤ Real.sqrt β / 2) :
    |β / b - Real.sqrt β| ≤ 2 * |b - Real.sqrt β| :=
  have hs := Real.sqrt_pos_of_pos hβ
  have hsb : Real.sqrt β ≤ 2 * b := by linarith only [(abs_le.mp hb).1]
  have hb' : 0 < b := by linarith only [hsb, hs]
  have hid : β / b - Real.sqrt β = Real.sqrt β / b * (Real.sqrt β - b) := by
    rw [div_mul_eq_mul_div, mul_sub, Real.mul_self_sqrt hβ.le, sub_div,
      mul_div_cancel_right₀ _ hb'.ne']
  calc
    _ = Real.sqrt β / b * |b - Real.sqrt β| := by
      rw [hid, abs_mul, abs_of_pos (div_pos hs hb'), abs_sub_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb').mpr hsb) (abs_nonneg _)

private theorem eventually_weber_gaussian_small {α D ε : ℝ} (hα : α < 1 / 3)
    (hD : 0 < D) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ u y : ℝ, |u| ≤ D / R → |y| ≤ R ^ α → |u| * y ^ 2 ≤ ε :=
  have hgap : 0 < 1 - α * 2 := by linarith only [hα]
  have ht := (tendsto_rpow_neg_atTop hgap).const_mul D
  ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually_lt_const (by simpa only [mul_zero] using hε))).mono
    fun R ⟨hR, hsmall⟩ u y hu hy =>
      calc
        _ ≤ D / R * (R ^ α) ^ 2 := mul_le_mul hu
          (sq_le_sq.mpr (hy.trans (le_abs_self _))) (sq_nonneg _) (div_pos hD hR).le
        _ = D * R ^ (-(1 - α * 2)) := by
          rw [neg_sub, Real.rpow_sub_one hR.ne', Real.rpow_mul hR.le, Real.rpow_two,
            div_mul_eq_mul_div, mul_div_assoc]
        _ ≤ _ := hsmall.le

/-- The same quadratic bound controls the logarithm with the manuscript's
shift by two, hence also the logarithm of the actual power base. -/
private theorem weber_changes_le {β b y δ : ℝ} (hβ : 0 < β) (hy : 1 ≤ |y|)
    (hsmall : |b - Real.sqrt β| * y ^ 2 ≤ min (Real.sqrt β / 2) (δ / 4)) :
    |(β / b - Real.sqrt β) * Real.log (|y|)| ≤ δ ∧ |(b - Real.sqrt β) * y ^ 2| ≤ δ :=
  have hyy : |y| ≤ y ^ 2 := (le_self_pow₀ hy two_ne_zero).trans_eq (sq_abs y)
  have hb : |b - Real.sqrt β| ≤ Real.sqrt β / 2 :=
    (le_mul_of_one_le_right (abs_nonneg _) (hy.trans hyy)).trans (le_min_iff.mp hsmall).1
  have hp := weber_power_coef_le hβ hb
  have hg := (le_min_iff.mp hsmall).2
  have hlog : Real.log |y| ≤ Real.log (2 + |y|) :=
    Real.log_le_log (zero_lt_one.trans_le hy) (le_add_of_nonneg_left zero_le_two)
  have hshift : Real.log (2 + |y|) ≤ 2 * y ^ 2 :=
    (Real.log_le_sub_one_of_pos (add_pos zero_lt_two (zero_lt_one.trans_le hy))).trans
      (by linarith only [hy, hyy])
  ⟨calc
    _ = |β / b - Real.sqrt β| * Real.log |y| := by
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg hy)]
    _ ≤ 2 * |b - Real.sqrt β| * (2 * y ^ 2) := mul_le_mul hp (hlog.trans hshift)
        (Real.log_nonneg hy) ((abs_nonneg _).trans hp)
    _ ≤ δ := by linarith only [hg],
   calc
    _ = |b - Real.sqrt β| * y ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    _ ≤ δ := by linarith only [hg, mul_nonneg (abs_nonneg (b - Real.sqrt β)) (sq_nonneg y)]⟩

/-- Replacing the finite Weber coefficient, power and Gaussian by their limiting
values incurs arbitrarily small relative error uniformly on the left window. -/
theorem eventually_weber_ratio {β α D C ε : ℝ} (hβ : 0 < β) (hα : α < 1 / 3)
    (hD : 0 < D) (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ b y A r : ℝ,
      |b - Real.sqrt β| ≤ D / R → 1 ≤ -y → -y ≤ R ^ α →
      |A / C - 1| ≤ δ → |r| ≤ δ →
      |(A * |y| ^ ((β / b - 1) / 2) * Real.exp (-b * y ^ 2 / 2) * (1 + r)) /
          (C * |y| ^ ((Real.sqrt β - 1) / 2) * Real.exp (-Real.sqrt β * y ^ 2 / 2)) - 1| ≤ ε :=
  match weber_product_near_one hε with
  | ⟨δ, hδ, hnear⟩ =>
    have htol : 0 < min (Real.sqrt β / 2) (δ / 4) :=
      lt_min (half_pos (Real.sqrt_pos_of_pos hβ)) (by positivity)
    ⟨δ, hδ, (eventually_weber_gaussian_small hα hD htol).mono
      fun R hR b y A r hb hy hya hA hr =>
        have hy' : 1 ≤ |y| := hy.trans (neg_le_abs _)
        have hyR : |y| ≤ R ^ α :=
          (abs_of_nonpos (neg_nonneg.mp (zero_le_one.trans hy))).trans_le hya
        have h := weber_changes_le hβ hy' (hR _ _ hb hyR)
        by simpa only [weber_ratio_eq hC (zero_lt_one.trans_le hy')] using
          hnear (A / C) r _ _ hA hr h.1 h.2⟩

end GiantVortex.Shape
end
