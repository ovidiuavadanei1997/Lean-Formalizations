module

public import GiantVortex.Frozen.InterfaceTheoremV1
public import GiantVortex.CHMOExponentialBarrier
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open Set Filter
open scoped Topology

namespace GiantVortex.InterfaceAffinePhaseBounds

/-- A finite zero left limit and actual concavity force nonpositivity on
the entire left half-line, including its endpoint. -/
theorem nonpos_of_second_deriv_nonpos_tendsto_zero_left
    {h : ℝ → ℝ} {Y : ℝ} (hh : ContDiff ℝ 2 h)
    (hsecond : ∀ y ≤ Y, deriv (deriv h) y ≤ 0)
    (hleft : Tendsto h atBot (𝓝 0)) : ∀ y ≤ Y, h y ≤ 0 := by
  have hdiff : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hddiff : Differentiable ℝ (deriv h) := hh.differentiable_deriv_two
  have hconc : ConcaveOn ℝ (Iic Y) h :=
    concaveOn_of_deriv2_nonpos' (convex_Iic Y)
      hdiff.differentiableOn hddiff.differentiableOn
      (fun x hx => hsecond x hx)
  have hprime : ∀ x ≤ Y, deriv h x ≤ 0 := by
    intro x hx
    have hden : Tendsto (fun t : ℝ => x - t) atBot atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_left atBot x tendsto_neg_atBot_atTop
    have hslope : Tendsto (fun t : ℝ => (h x - h t) / (x - t)) atBot (𝓝 0) :=
      (hleft.const_sub (h x)).div_atTop hden
    apply ge_of_tendsto hslope
    filter_upwards [eventually_lt_atBot x] with t ht
    have hs := hconc.deriv_le_slope (ht.le.trans hx) hx ht (hdiff x)
    simpa only [slope_def_field] using hs
  have hanti : AntitoneOn h (Iic Y) :=
    antitoneOn_of_deriv_nonpos (convex_Iic Y) hh.continuous.continuousOn
      hdiff.differentiableOn
      (fun x hx => hprime x (show x ∈ Iic Y from interior_subset hx))
  intro y hy
  apply ge_of_tendsto hleft
  filter_upwards [eventually_le_atBot y] with t ht
  exact hanti (ht.trans hy) hy ht

private theorem second_deriv_sub {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (fun t => f t - g t)) x =
      deriv (deriv f) x - deriv (deriv g) x := by
  have hd : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t :=
    funext fun t => deriv_fun_sub (hf.differentiable (by norm_num) t)
      (hg.differentiable (by norm_num) t)
  rw [hd]
  exact deriv_fun_sub (hf.differentiable_deriv_two x) (hg.differentiable_deriv_two x)

/-- Left comparison obtained from proved curvature and value limits. -/
theorem le_of_second_deriv_le_tendsto_zero_left
    {f g : ℝ → ℝ} {Y : ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hsecond : ∀ y ≤ Y, deriv (deriv f) y ≤ deriv (deriv g) y)
    (hfleft : Tendsto f atBot (𝓝 0)) (hgleft : Tendsto g atBot (𝓝 0)) :
    ∀ y ≤ Y, f y ≤ g y := by
  have hlim : Tendsto (fun y => f y - g y) atBot (𝓝 0) := by
    simpa only [sub_zero] using hfleft.sub hgleft
  have h := nonpos_of_second_deriv_nonpos_tendsto_zero_left (hf.sub hg)
    (fun y hy => by rw [second_deriv_sub hf hg]; exact sub_nonpos.mpr (hsecond y hy)) hlim
  intro y hy
  exact sub_nonpos.mp (h y hy)

/-- Literal auxiliary majorant for the twice-integrated gauge forcing. -/
@[expose] noncomputable def leftGaugeBarrier (c Y y : ℝ) : ℝ :=
  ((c + 2 * (Y - y)) / 18 + 1 / 27) * Real.exp (6 * (y - Y))

private theorem contDiff_leftGaugeBarrier (c Y : ℝ) :
    ContDiff ℝ 2 (leftGaugeBarrier c Y) := by
  unfold leftGaugeBarrier
  fun_prop

private theorem hasDerivAt_exp_shift (r Y y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (r * (t - Y)))
      (r * Real.exp (r * (y - Y))) y := by
  have hd := (((hasDerivAt_id y).sub_const Y).const_mul r).exp
  simp only [id_eq, mul_one] at hd
  convert hd using 1
  ring

private theorem hasDerivAt_leftGaugeBarrier (c Y y : ℝ) :
    HasDerivAt (leftGaugeBarrier c Y)
      (((c + 2 * (Y - y)) / 3 + 1 / 9) * Real.exp (6 * (y - Y))) y := by
  have haff : HasDerivAt (fun t : ℝ => (c + 2 * (Y - t)) / 18 + 1 / 27)
      (-1 / 9) y := by
    convert (((((hasDerivAt_id y).const_sub Y).const_mul 2).const_add c).div_const 18).add_const
      (1 / 27 : ℝ) using 1 <;> norm_num
  have hd := haff.mul (hasDerivAt_exp_shift 6 Y y)
  convert hd using 1
  · rfl
  · ring

private theorem second_deriv_leftGaugeBarrier (c Y y : ℝ) :
    deriv (deriv (leftGaugeBarrier c Y)) y =
      2 * (c + 2 * (Y - y)) * Real.exp (6 * (y - Y)) := by
  have hd : deriv (leftGaugeBarrier c Y) = fun t =>
      ((c + 2 * (Y - t)) / 3 + 1 / 9) * Real.exp (6 * (t - Y)) :=
    funext fun t => (hasDerivAt_leftGaugeBarrier c Y t).deriv
  rw [hd]
  have haff : HasDerivAt (fun t : ℝ => (c + 2 * (Y - t)) / 3 + 1 / 9)
      (-2 / 3) y := by
    convert (((((hasDerivAt_id y).const_sub Y).const_mul 2).const_add c).div_const 3).add_const
      (1 / 9 : ℝ) using 1 <;> norm_num
  convert (haff.mul (hasDerivAt_exp_shift 6 Y y)).deriv using 1
  ring

private theorem tendsto_leftGaugeBarrier_atBot (c Y : ℝ) :
    Tendsto (leftGaugeBarrier c Y) atBot (𝓝 0) := by
  have hu : Tendsto (fun y : ℝ => 6 * (Y - y)) atBot atTop := by
    have hshift : Tendsto (fun y : ℝ => Y - y) atBot atTop := by
      convert tendsto_atTop_add_const_left atBot Y tendsto_neg_atBot_atTop using 1
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) hshift
  have hp : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have ht : Tendsto (fun u : ℝ =>
      (c / 18 + 1 / 27) * Real.exp (-u) + (1 / 54 : ℝ) * (u * Real.exp (-u)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c / 18 + 1 / 27)).add
        (hp.const_mul (1 / 54 : ℝ))
  apply (ht.comp hu).congr'
  exact Eventually.of_forall fun y => by
    simp only [Function.comp_def, leftGaugeBarrier]
    rw [show -(6 * (Y - y)) = 6 * (y - Y) by ring]
    ring

private theorem second_deriv_reflect (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun t : ℝ => f (-t))) x = deriv (deriv f) (-x) := by
  have hd : deriv (fun t : ℝ => f (-t)) = fun t => -deriv f (-t) := by
    funext t
    exact deriv_comp_neg f t
  rw [hd, deriv.fun_neg, deriv_comp_neg, neg_neg]

/-- Uniform affine-phase control for any supplied literal BVP. The lower
coupling scale and explicit finite cutoff are the only additional data. -/
theorem gauge_affine_phase_bound {β : Ioo (0 : ℝ) 4} {b a : ℝ}
    (hb : 0 < b) (hbβ : b ≤ (β : ℝ)) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) :
    (U.2 (-a) + Real.sqrt (β : ℝ) * (-a) ≤ U.2 (-a) / 18 + 1 / 27) ∧
      U.2 (-a) ≤ 3 * a + 1 ∧ U.2 0 ≤ 3 * a + 1 := by
  obtain ⟨V, _, huniq, hs, _hH⟩ :=
    interface_exists_unique (β : ℝ) β.property.1 β.property.2
  have hUV : U = V := huniq U hU
  rw [← hUV] at hs
  have hΦ := hU.1
  have hΓ := hU.2.1
  have hΦd : Differentiable ℝ U.1 := hΦ.differentiable (by norm_num)
  have hΓd : Differentiable ℝ U.2 := hΓ.differentiable (by norm_num)
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hroot : Real.sqrt (β : ℝ) ≤ 2 := by
    have hfour : Real.sqrt (4 : ℝ) = 2 := by
      have h := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
      norm_num at h
      exact h
    simpa only [hfour] using Real.sqrt_le_sqrt β.property.2.le
  let g : ℝ → ℝ := fun y => U.2 y + Real.sqrt (β : ℝ) * y
  have hg : ContDiff ℝ 2 g := hΓ.add (contDiff_const.mul contDiff_id)
  have hgd (y : ℝ) : HasDerivAt g (deriv U.2 y + Real.sqrt (β : ℝ)) y := by
    simpa only [g, id_eq, mul_one] using (hΓd y).hasDerivAt.fun_add
      ((hasDerivAt_id y).const_mul (Real.sqrt (β : ℝ)))
  have hgdd (y : ℝ) : deriv (deriv g) y = deriv (deriv U.2) y := by
    have hd : deriv g = fun t => deriv U.2 t + Real.sqrt (β : ℝ) :=
      funext fun t => (hgd t).deriv
    rw [hd]
    exact ((hΓ.differentiable_deriv_two y).hasDerivAt.add_const _).deriv
  have hgleft : Tendsto g atBot (𝓝 0) := hU.2.2.2.2.2.1
  have hgmono : Monotone g := monotone_of_deriv_nonneg
    (fun y => (hgd y).differentiableAt) (fun y => by
      rw [(hgd y).deriv]
      linarith only [(hs y).2.2.2.2.1])
  have hgnonneg (y : ℝ) : 0 ≤ g y := by
    apply le_of_tendsto hgleft
    filter_upwards [eventually_le_atBot y] with t ht
    exact hgmono ht
  have hΓlower (y : ℝ) : Real.sqrt (β : ℝ) * (-y) ≤ U.2 y := by
    have h := hgnonneg y
    dsimp only [g] at h
    linarith only [h]
  have hscalarcurve : ∀ y ≤ -a, 9 * U.1 y ≤ deriv (deriv U.1) y := by
    intro y hy
    have hy0 : 0 ≤ -y := by linarith only [ha0, hy]
    have hy2 : a ^ 2 ≤ y ^ 2 := by
      have hp := mul_nonneg (show 0 ≤ -y - a by linarith only [hy])
        (show 0 ≤ -y + a by linarith only [hy0, ha0])
      nlinarith only [hp]
    have hΓsq : (β : ℝ) * y ^ 2 ≤ U.2 y ^ 2 := by
      calc
        (β : ℝ) * y ^ 2 = (Real.sqrt (β : ℝ) * (-y)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt β.property.1.le, neg_sq]
        _ ≤ U.2 y ^ 2 :=
          (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hy0) (hs y).2.2.2.1.le).mpr
            (hΓlower y)
    have hp₁ := mul_le_mul_of_nonneg_left hy2 hb.le
    have hp₂ := mul_nonneg (sub_nonneg.mpr hbβ) (sq_nonneg y)
    have hcoef : 9 ≤ U.2 y ^ 2 - (β : ℝ) := by
      nlinarith only [hΓsq, hp₁, hp₂, hba, β.property.2]
    have hm := mul_nonneg (sub_nonneg.mpr hcoef) (hs y).1.le
    have hcubic := mul_nonneg
      (mul_nonneg β.property.1.le (hs y).1.le) (sq_nonneg (U.1 y))
    rw [hU.2.2.1]
    nlinarith only [hm, hcubic]
  let f : ℝ → ℝ := fun x => U.1 (-x)
  have hf : ContDiff ℝ 2 f := hΦ.comp contDiff_id.neg
  have hfbound : ∀ x ≥ a, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x _hx
    exact ⟨(hs (-x)).1.le, (hs (-x)).2.1.le⟩
  have hfcurve : ∀ x ≥ a, (3 : ℝ) ^ 2 * f x ≤ deriv (deriv f) x := by
    intro x hx
    simpa only [f, second_deriv_reflect, show (3 : ℝ) ^ 2 = 9 by norm_num]
      using hscalarcurve (-x) (by linarith only [hx])
  have hfexp := CHMOBarrier.le_exp_of_bounded_nonneg_curvature
    (by norm_num : (0 : ℝ) < 3) hf hfbound hfcurve
  have hΦexp : ∀ y ≤ -a, U.1 y ≤ Real.exp (3 * (y + a)) := by
    intro y hy
    have h := hfexp (-y) (by linarith only [hy])
    have hfa : f a ≤ 1 := (hfbound a le_rfl).2
    have hle := h.trans (mul_le_mul_of_nonneg_right hfa (Real.exp_pos _).le)
    simpa only [f, neg_neg, one_mul, show -3 * (-y - a) = 3 * (y + a) by ring] using hle
  have hΓprime : ∀ y, -(2 : ℝ) ≤ deriv U.2 y := by
    intro y
    linarith only [hroot, (hs y).2.2.2.2.1]
  have hΓupper : ∀ y ≤ -a, U.2 y ≤ U.2 (-a) + 2 * (-a - y) := by
    intro y hy
    have h := convex_univ.mul_sub_le_image_sub_of_le_deriv
      hΓ.continuous.continuousOn hΓd.differentiableOn
      (fun t _ => hΓprime t) y (mem_univ _) (-a) (mem_univ _) hy
    linarith only [h]
  have hcurve : ∀ y ≤ -a,
      deriv (deriv g) y ≤ deriv (deriv (leftGaugeBarrier (U.2 (-a)) (-a))) y := by
    intro y hy
    have hsq : U.1 y ^ 2 ≤ Real.exp (6 * (y + a)) := by
      have h := (sq_le_sq₀ (hs y).1.le (Real.exp_pos _).le).mpr (hΦexp y hy)
      have he : (Real.exp (3 * (y + a))) ^ 2 = Real.exp (6 * (y + a)) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      simpa only [he] using h
    have hp₁ := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hs y).2.2.2.1.le)
    have hp₂ := mul_le_mul_of_nonneg_right (hΓupper y hy) (Real.exp_pos (6 * (y + a))).le
    rw [hgdd, hU.2.2.2.1, second_deriv_leftGaugeBarrier]
    simp only [sub_neg_eq_add]
    nlinarith only [hp₁, hp₂]
  have hcomp := le_of_second_deriv_le_tendsto_zero_left hg
    (contDiff_leftGaugeBarrier (U.2 (-a)) (-a)) hcurve hgleft
    (tendsto_leftGaugeBarrier_atBot (U.2 (-a)) (-a))
  have hphase : U.2 (-a) + Real.sqrt (β : ℝ) * (-a) ≤ U.2 (-a) / 18 + 1 / 27 := by
    have h := hcomp (-a) le_rfl
    simpa only [g, leftGaugeBarrier, sub_self, mul_zero, zero_add, add_zero,
      Real.exp_zero, mul_one] using h
  have hΓa : U.2 (-a) ≤ 3 * a + 1 := by
    have hp := mul_le_mul_of_nonneg_right hroot ha0
    nlinarith only [hphase, hp, ha0]
  have hΓanti : Antitone U.2 := antitone_of_deriv_nonpos hΓd
    (fun y => (hs y).2.2.2.2.2.1.le)
  exact ⟨hphase, hΓa, (hΓanti (by linarith only [ha0] : -a ≤ 0)).trans hΓa⟩

/-- The original affine-normalized gauge has a uniform finite-point bound. -/
theorem gauge_at_zero_le {β : Ioo (0 : ℝ) 4} {b a : ℝ}
    (hb : 0 < b) (hbβ : b ≤ (β : ℝ)) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) :
    U.2 0 ≤ 3 * a + 1 :=
  (gauge_affine_phase_bound hb hbβ ha hba hU).2.2

end GiantVortex.InterfaceAffinePhaseBounds

end
