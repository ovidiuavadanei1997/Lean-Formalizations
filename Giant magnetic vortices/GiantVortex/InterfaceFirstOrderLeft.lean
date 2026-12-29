module

public import GiantVortex.InterfaceGaugeGaussian
public import GiantVortex.InterfaceCompactFamilies
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform low-order left estimates for arbitrary literal interface BVPs.
The constant is chosen before the parameter and the actual supplied BVP.
No continuity of a profile family, derivative endpoint, or extra tail bound
is a premise. -/

public section

open Set
open scoped ContDiff

namespace GiantVortex.InterfaceFirstOrderLeft

private theorem deriv_le_unit_value {f : ℝ → ℝ} {Y x : ℝ}
    (hf : ContDiff ℝ 2 f)
    (hsecond : ∀ t ≤ Y, 0 ≤ deriv (deriv f) t)
    (hfx : 0 ≤ f x) (hx : x + 1 ≤ Y) : deriv f x ≤ f (x + 1) := by
  have hd := hf.differentiable (by norm_num)
  have hconv : ConvexOn ℝ (Iic Y) f :=
    convexOn_of_deriv2_nonneg' (convex_Iic Y) hd.differentiableOn
      hf.differentiable_deriv_two.differentiableOn (fun t ht => hsecond t ht)
  have hxY : x ∈ Iic Y := by
    change x ≤ Y
    linarith only [hx]
  have hs := hconv.deriv_le_slope hxY hx
    (by linarith : x < x + 1) (hd x)
  have hsec : deriv f x ≤ f (x + 1) - f x := by
    simpa only [slope_def_field, show x + 1 - x = 1 by ring, div_one] using hs
  linarith only [hsec, hfx]

private theorem weaken_gaussian {q : ℝ} (hq : 0 ≤ q) (y : ℝ) :
    Real.exp (-(q / 2) * y ^ 2) ≤ Real.exp (-(q / 4) * y ^ 2) := by
  apply Real.exp_le_exp.mpr
  have hp := mul_nonneg hq (sq_nonneg y)
  nlinarith only [hp]

private theorem shifted_gaussian {q : ℝ} (hq : 0 ≤ q) (y : ℝ) :
    Real.exp (-(q / 2) * (y + 1) ^ 2) ≤
      Real.exp (q / 2) * Real.exp (-(q / 4) * y ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : y ^ 2 / 2 - 1 ≤ (y + 1) ^ 2 := by
    nlinarith only [sq_nonneg (y + 2)]
  have hp := mul_le_mul_of_nonneg_left hs (div_nonneg hq (by norm_num : (0 : ℝ) ≤ 2))
  nlinarith only [hp]

/-- A common Gaussian estimate for both values and first derivatives at the
left endpoint, for every literal interface BVP. The affine remainder and its
derivative are displayed literally; C depends only on b and a. -/
theorem exists_uniform_first_order_left_bound {b a : ℝ}
    (hb : 0 < b) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Ioo (0 : ℝ) 4, b ≤ (β : ℝ) →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceSolution β U → ∀ y ≤ -1,
        |U.1 y| + |deriv U.1 y| +
          |U.2 y + Real.sqrt (β : ℝ) * y| +
          |deriv U.2 y + Real.sqrt (β : ℝ)| ≤
            C * Real.exp (-(Real.sqrt (b / 2) / 4) * y ^ 2) := by
  let q : ℝ := Real.sqrt (b / 2)
  let G : ℝ := 3 * a + 1
  let D : ℝ := (G + 2) * Real.exp (4 * q) / (q / 2) ^ 2
  let K : ℝ := Real.exp (2 * q) + Real.exp (2 * q + q / 2) +
    D + D * Real.exp (q / 2)
  let B : ℝ := 10 * a + 11
  let C : ℝ := K + B * Real.exp ((q / 4) * (a + 1) ^ 2) + 1
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith only [hb])
  have hD : 0 < D := by
    dsimp only [D, G]
    exact div_pos (mul_pos (by linarith only [ha]) (Real.exp_pos _))
      (sq_pos_of_pos (div_pos hq (by norm_num)))
  have hK : 0 < K := by dsimp only [K]; positivity
  have hB : 0 < B := by dsimp only [B]; linarith only [ha]
  have hC : 0 < C := by dsimp only [C]; positivity
  have hKC : K ≤ C := by
    have hp := (mul_pos hB (Real.exp_pos ((q / 4) * (a + 1) ^ 2))).le
    dsimp only [C]
    linarith only [hp]
  have hBC : B * Real.exp ((q / 4) * (a + 1) ^ 2) ≤ C := by
    dsimp only [C]
    linarith only [hK]
  refine ⟨C, hC, ?_⟩
  intro β hbβ U hU
  obtain ⟨V, _hV, huniq, hs, _hH⟩ :=
    interface_exists_unique (β : ℝ) β.property.1 β.property.2
  have hUV : U = V := huniq U hU
  rw [← hUV] at hs
  let g : ℝ → ℝ := fun y => U.2 y + Real.sqrt (β : ℝ) * y
  have hg : ContDiff ℝ 2 g := hU.2.1.add (contDiff_const.mul contDiff_id)
  have hgd (y : ℝ) : HasDerivAt g (deriv U.2 y + Real.sqrt (β : ℝ)) y := by
    simpa only [g, id_eq, mul_one] using
      (hU.2.1.differentiable (by norm_num) y).hasDerivAt.fun_add
        ((hasDerivAt_id y).const_mul (Real.sqrt (β : ℝ)))
  have hgdd (y : ℝ) : deriv (deriv g) y = deriv (deriv U.2) y := by
    have hd : deriv g = fun t => deriv U.2 t + Real.sqrt (β : ℝ) :=
      funext fun t => (hgd t).deriv
    rw [hd]
    exact ((hU.2.1.differentiable_deriv_two y).hasDerivAt.add_const _).deriv
  have hgnonneg (y : ℝ) : 0 ≤ g y :=
    InterfaceLeftGaussian.affine_remainder_nonneg hU y
  have hgprimepos (y : ℝ) : 0 < deriv U.2 y + Real.sqrt (β : ℝ) := by
    linarith only [(hs y).2.2.2.2.1]
  have hgcurve : ∀ y ≤ -a, 0 ≤ deriv (deriv g) y := by
    intro y _hy
    rw [hgdd]
    exact (hs y).2.2.2.2.2.2.le
  have hΦcurve : ∀ y ≤ -a, 0 ≤ deriv (deriv U.1) y := by
    intro y hy
    have hy0 : 0 ≤ -y := by linarith only [hy, ha0]
    have hy2 : a ^ 2 ≤ y ^ 2 := by
      have hp := mul_nonneg (show 0 ≤ -y - a by linarith only [hy])
        (show 0 ≤ -y + a by linarith only [hy, ha0])
      nlinarith only [hp]
    have hΓlower : Real.sqrt (β : ℝ) * (-y) ≤ U.2 y := by
      have hh := hgnonneg y
      dsimp only [g] at hh
      linarith only [hh]
    have hΓsq : (β : ℝ) * y ^ 2 ≤ U.2 y ^ 2 := by
      calc
        (β : ℝ) * y ^ 2 = (Real.sqrt (β : ℝ) * (-y)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt β.property.1.le, neg_sq]
        _ ≤ U.2 y ^ 2 :=
          (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hy0) (hs y).2.2.2.1.le).mpr hΓlower
    have hbaΓ : b * a ^ 2 ≤ U.2 y ^ 2 := by
      calc
        b * a ^ 2 ≤ b * y ^ 2 := mul_le_mul_of_nonneg_left hy2 hb.le
        _ ≤ (β : ℝ) * y ^ 2 := mul_le_mul_of_nonneg_right hbβ (sq_nonneg y)
        _ ≤ U.2 y ^ 2 := hΓsq
    have hcoef : 0 ≤ U.2 y ^ 2 - (β : ℝ) := by
      linarith only [hbaΓ, hba, β.property.2]
    have hlinear := mul_nonneg hcoef (hs y).1.le
    have hcubic := mul_nonneg
      (mul_nonneg β.property.1.le (hs y).1.le) (sq_nonneg (U.1 y))
    rw [hU.2.2.1]
    nlinarith only [hlinear, hcubic]
  have hΦvalue : ∀ y ≤ -2, U.1 y ≤
      Real.exp (2 * q) * Real.exp (-(q / 2) * y ^ 2) := by
    intro y hy
    have hh := InterfaceLeftGaussian.scalar_left_gaussian hb hbβ hU y hy
    change U.1 y ≤ Real.exp (-q * (y ^ 2 - 4) / 2) at hh
    calc
      U.1 y ≤ Real.exp (-q * (y ^ 2 - 4) / 2) := hh
      _ = Real.exp (2 * q) * Real.exp (-(q / 2) * y ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hgvalue := InterfaceGaugeGaussian.gauge_left_gaussian hb hbβ ha hba hU
  change ∀ y ≤ -a, 0 ≤ g y ∧ g y ≤ D * Real.exp (-(q / 2) * y ^ 2) at hgvalue
  intro y hy
  change |U.1 y| + |deriv U.1 y| + |g y| +
    |deriv U.2 y + Real.sqrt (β : ℝ)| ≤ C * Real.exp (-(q / 4) * y ^ 2)
  rw [abs_of_pos (hs y).1, abs_of_pos (hs y).2.2.1,
    abs_of_nonneg (hgnonneg y), abs_of_pos (hgprimepos y)]
  by_cases hyfar : y ≤ -a - 1
  · have hy1 : y + 1 ≤ -a := by linarith only [hyfar]
    have hy2 : y ≤ -2 := by linarith only [hyfar, ha]
    have hy12 : y + 1 ≤ -2 := by linarith only [hy1, ha]
    have hΦprime : deriv U.1 y ≤ U.1 (y + 1) :=
      deriv_le_unit_value hU.1 hΦcurve (hs y).1.le hy1
    have hgprime : deriv U.2 y + Real.sqrt (β : ℝ) ≤ g (y + 1) := by
      rw [← (hgd y).deriv]
      exact deriv_le_unit_value hg hgcurve (hgnonneg y) hy1
    have hΦ0 : U.1 y ≤ Real.exp (2 * q) * Real.exp (-(q / 4) * y ^ 2) :=
      (hΦvalue y hy2).trans (mul_le_mul_of_nonneg_left
        (weaken_gaussian hq.le y) (Real.exp_pos _).le)
    have hΦ1 : deriv U.1 y ≤
        Real.exp (2 * q + q / 2) * Real.exp (-(q / 4) * y ^ 2) := by
      calc
        deriv U.1 y ≤ U.1 (y + 1) := hΦprime
        _ ≤ Real.exp (2 * q) * Real.exp (-(q / 2) * (y + 1) ^ 2) := hΦvalue (y + 1) hy12
        _ ≤ Real.exp (2 * q) *
            (Real.exp (q / 2) * Real.exp (-(q / 4) * y ^ 2)) :=
          mul_le_mul_of_nonneg_left (shifted_gaussian hq.le y) (Real.exp_pos _).le
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]
    have hg0 : g y ≤ D * Real.exp (-(q / 4) * y ^ 2) :=
      ((hgvalue y (by linarith only [hyfar])).2).trans
        (mul_le_mul_of_nonneg_left (weaken_gaussian hq.le y) hD.le)
    have hg1 : deriv U.2 y + Real.sqrt (β : ℝ) ≤
        (D * Real.exp (q / 2)) * Real.exp (-(q / 4) * y ^ 2) := by
      calc
        deriv U.2 y + Real.sqrt (β : ℝ) ≤ g (y + 1) := hgprime
        _ ≤ D * Real.exp (-(q / 2) * (y + 1) ^ 2) := (hgvalue (y + 1) hy1).2
        _ ≤ D * (Real.exp (q / 2) * Real.exp (-(q / 4) * y ^ 2)) :=
          mul_le_mul_of_nonneg_left (shifted_gaussian hq.le y) hD.le
        _ = _ := by ring
    calc
      U.1 y + deriv U.1 y + g y + (deriv U.2 y + Real.sqrt (β : ℝ)) ≤
          K * Real.exp (-(q / 4) * y ^ 2) := by
            dsimp only [K]
            nlinarith only [hΦ0, hΦ1, hg0, hg1]
      _ ≤ C * Real.exp (-(q / 4) * y ^ 2) :=
        mul_le_mul_of_nonneg_right hKC (Real.exp_pos _).le
  · have hystrip : -a - 1 ≤ y := (lt_of_not_ge hyfar).le
    have hy0 : y ≤ 0 := by linarith only [hy]
    have hyabs : |y| ≤ a + 1 := by
      rw [abs_of_nonpos hy0]
      linarith only [hystrip]
    obtain ⟨hΓ, hΦprime, _hΓprime, _hΦsecond, _hΓsecond, _hstate⟩ :=
      InterfaceCompactFamilies.quantitative_bounds hb hbβ ha hba hU y
    have hΓupper : U.2 y ≤ 5 * a + 3 := by
      rw [abs_of_pos (hs y).2.2.2.1] at hΓ
      linarith only [hΓ, hyabs]
    have hΦprimeupper : deriv U.1 y ≤ 5 * a + 5 := by
      rw [abs_of_pos (hs y).2.2.1, abs_of_pos (hs y).2.2.2.1] at hΦprime
      linarith only [hΦprime, hΓupper]
    have hgupper : g y ≤ 5 * a + 3 := by
      have hp := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (β : ℝ)) hy0
      dsimp only [g]
      linarith only [hΓupper, hp]
    have hroot : Real.sqrt (β : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr
      ⟨by norm_num, by linarith only [β.property.2]⟩
    have hgprimeupper : deriv U.2 y + Real.sqrt (β : ℝ) ≤ 2 := by
      linarith only [(hs y).2.2.2.2.2.1, hroot]
    have hsum : U.1 y + deriv U.1 y + g y +
        (deriv U.2 y + Real.sqrt (β : ℝ)) ≤ B := by
      dsimp only [B]
      linarith only [(hs y).2.1, hΦprimeupper, hgupper, hgprimeupper]
    have hy2 : y ^ 2 ≤ (a + 1) ^ 2 := by
      have hp := mul_nonneg
        (show 0 ≤ y + (a + 1) by linarith only [hystrip])
        (show 0 ≤ a + 1 - y by linarith only [ha, hy])
      nlinarith only [hp]
    have hexp : 1 ≤ Real.exp ((q / 4) * (a + 1) ^ 2) *
        Real.exp (-(q / 4) * y ^ 2) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have hp := mul_nonneg (div_nonneg hq.le (by norm_num : (0 : ℝ) ≤ 4))
        (sub_nonneg.mpr hy2)
      nlinarith only [hp]
    calc
      U.1 y + deriv U.1 y + g y + (deriv U.2 y + Real.sqrt (β : ℝ)) ≤ B := hsum
      _ ≤ B * (Real.exp ((q / 4) * (a + 1) ^ 2) * Real.exp (-(q / 4) * y ^ 2)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hB.le
      _ = (B * Real.exp ((q / 4) * (a + 1) ^ 2)) * Real.exp (-(q / 4) * y ^ 2) := by ring
      _ ≤ C * Real.exp (-(q / 4) * y ^ 2) :=
        mul_le_mul_of_nonneg_right hBC (Real.exp_pos _).le

end GiantVortex.InterfaceFirstOrderLeft

end
