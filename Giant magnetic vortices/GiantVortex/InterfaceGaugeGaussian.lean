module

public import GiantVortex.InterfaceAffinePhaseBounds
public import GiantVortex.InterfaceLeftGaussian
public import GiantVortex.CHMOGaussianBarrier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Gaussian bound for the actual affine gauge remainder

The finite phase bound and source gauge slope control the actual gauge
forcing. The proved scalar Gaussian estimate controls its other factor.
A literal Gaussian comparison function then dominates the second derivative
of the affine remainder on the whole left half-line. Both actual left value
limits are proved or supplied by the literal BVP; no improper integral or
derivative endpoint is assumed.

This asserts only the low-order gauge value estimate, without a derivative
tail or parameter continuity.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.InterfaceGaugeGaussian

private theorem tendsto_gaussian_atBot {c : ℝ} (hc : 0 < c) (D : ℝ) :
    Tendsto (fun y : ℝ => D * Real.exp (-c * y ^ 2)) atBot (𝓝 0) := by
  have hsq : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
    have hp : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    have hn : Tendsto (fun y : ℝ => -y) atBot atTop := tendsto_neg_atBot_atTop
    simpa only [Function.comp_def, neg_sq] using hp.comp hn
  have he : Tendsto (fun y : ℝ => Real.exp (-c * y ^ 2)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hsq.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  simpa only [mul_zero] using he.const_mul D

/-- A literal Gaussian bound on the same affine remainder of an arbitrary
supplied BVP. Every displayed constant is explicitly computed from b and a;
none is an additional tail or integrability assumption. -/
theorem gauge_left_gaussian {β : Ioo (0 : ℝ) 4} {b a : ℝ}
    (hb : 0 < b) (hbβ : b ≤ (β : ℝ)) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) :
    let q : ℝ := Real.sqrt (b / 2)
    let c : ℝ := q / 2
    let G : ℝ := 3 * a + 1
    let D : ℝ := (G + 2) * Real.exp (4 * q) / c ^ 2
    ∀ y ≤ -a, 0 ≤ U.2 y + Real.sqrt (β : ℝ) * y ∧
      U.2 y + Real.sqrt (β : ℝ) * y ≤ D * Real.exp (-c * y ^ 2) := by
  let q : ℝ := Real.sqrt (b / 2)
  let c : ℝ := q / 2
  let G : ℝ := 3 * a + 1
  let D : ℝ := (G + 2) * Real.exp (4 * q) / c ^ 2
  change ∀ y ≤ -a, 0 ≤ U.2 y + Real.sqrt (β : ℝ) * y ∧
    U.2 y + Real.sqrt (β : ℝ) * y ≤ D * Real.exp (-c * y ^ 2)
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith only [hb])
  have hq2 : q ^ 2 = b / 2 := Real.sq_sqrt (by linarith only [hb])
  have hqle : q ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by linarith only [hbβ, β.property.2]⟩
  have hc : 0 < c := by dsimp only [c]; linarith only [hq]
  have hcq : c ≤ q := by dsimp only [c]; linarith only [hq]
  have hG : 0 ≤ G := by dsimp only [G]; linarith only [ha]
  have hD : 0 < D := by
    dsimp only [D]
    exact div_pos (mul_pos (by linarith only [hG]) (Real.exp_pos _)) (sq_pos_of_pos hc)
  have hDc : D * c ^ 2 = (G + 2) * Real.exp (4 * q) := by
    dsimp only [D]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne')
  have hq2a : 8 ≤ q ^ 2 * a ^ 2 := by
    rw [hq2]
    nlinarith only [hba]
  have hqa : 4 ≤ q * a ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hqle) (mul_nonneg hq.le (sq_nonneg a))
    nlinarith only [hp, hq2a]
  have hca : 1 ≤ c * a ^ 2 := by
    dsimp only [c]
    nlinarith only [hqa]
  obtain ⟨V, _, huniq, hs, _hH⟩ :=
    interface_exists_unique (β : ℝ) β.property.1 β.property.2
  have hUV : U = V := huniq U hU
  rw [← hUV] at hs
  have hΓ := hU.2.1
  have hΓd := hΓ.differentiable (by norm_num)
  have hroot : Real.sqrt (β : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by nlinarith only [β.property.2]⟩
  have hΓ0 : U.2 0 ≤ G :=
    InterfaceAffinePhaseBounds.gauge_at_zero_le hb hbβ ha hba hU
  have hΓprime : ∀ y, -(2 : ℝ) ≤ deriv U.2 y := by
    intro y
    linarith only [hroot, (hs y).2.2.2.2.1]
  have hΓupper : ∀ y ≤ -a, U.2 y ≤ G + 2 * (-y) := by
    intro y hy
    have hy0 : y ≤ 0 := by linarith only [hy, ha0]
    have h := convex_univ.mul_sub_le_image_sub_of_le_deriv
      hΓ.continuous.continuousOn hΓd.differentiableOn
      (fun t _ => hΓprime t) y (mem_univ _) 0 (mem_univ _) hy0
    linarith only [h, hΓ0]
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
  let B : ℝ → ℝ := fun y => D * Real.exp (-c * y ^ 2)
  have hBformula : B = CHMOBarrier.gaussianBoundaryBarrier (2 * c) 0 0 D 0 := by
    funext y
    have hexp : -(2 * c) * (y ^ 2 - (0 : ℝ) ^ 2) / 2 = -c * y ^ 2 := by ring
    simp only [B, CHMOBarrier.gaussianBoundaryBarrier, zero_mul, add_zero, hexp]
  have hB : ContDiff ℝ 2 B := by
    rw [hBformula]
    exact CHMOBarrier.contDiff_gaussianBoundaryBarrier (2 * c) 0 0 D 0
  have hBdd (y : ℝ) : deriv (deriv B) y =
      D * (4 * c ^ 2 * y ^ 2 - 2 * c) * Real.exp (-c * y ^ 2) := by
    rw [hBformula, CHMOBarrier.second_deriv_gaussianBoundaryBarrier]
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, mul_zero, zero_mul, add_zero]
    rw [show -(2 * c) * y ^ 2 / 2 = -c * y ^ 2 by ring]
    ring
  have hBleft : Tendsto B atBot (𝓝 0) := tendsto_gaussian_atBot hc D
  have hcurve : ∀ y ≤ -a, deriv (deriv g) y ≤ deriv (deriv B) y := by
    intro y hy
    have hy2 : a ^ 2 ≤ y ^ 2 := by
      have hp := mul_nonneg (show 0 ≤ -y - a by linarith only [hy])
        (show 0 ≤ -y + a by linarith only [hy, ha0])
      nlinarith only [hp]
    have hcy : 1 ≤ c * y ^ 2 :=
      hca.trans (mul_le_mul_of_nonneg_left hy2 hc.le)
    have hx0 : 0 ≤ -y := by linarith only [hy, ha]
    have hx1 : 1 ≤ -y := by linarith only [hy, ha]
    have hxy : -y ≤ y ^ 2 := by
      have hp := mul_nonneg hx0 (sub_nonneg.mpr hx1)
      nlinarith only [hp]
    have hysq : 1 ≤ y ^ 2 := hx1.trans hxy
    have hpoly : G + 2 * (-y) ≤ (G + 2) * y ^ 2 := by
      have hp := mul_nonneg hG (sub_nonneg.mpr hysq)
      nlinarith only [hp, hxy]
    have hΦsq : U.1 y ^ 2 ≤ Real.exp (4 * q) * Real.exp (-q * y ^ 2) := by
      have hΦ := InterfaceLeftGaussian.scalar_left_gaussian hb hbβ hU y
        (by linarith only [hy, ha])
      have hp := (sq_le_sq₀ (hs y).1.le (Real.exp_pos _).le).mpr hΦ
      have hexp : (Real.exp (-q * (y ^ 2 - 4) / 2)) ^ 2 =
          Real.exp (4 * q) * Real.exp (-q * y ^ 2) := by
        rw [pow_two, ← Real.exp_add]
        rw [show -q * (y ^ 2 - 4) / 2 + -q * (y ^ 2 - 4) / 2 =
          4 * q + -q * y ^ 2 by ring, Real.exp_add]
      change U.1 y ^ 2 ≤ (Real.exp (-q * (y ^ 2 - 4) / 2)) ^ 2 at hp
      rw [hexp] at hp
      exact hp
    have he : Real.exp (-q * y ^ 2) ≤ Real.exp (-c * y ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hp := mul_nonneg (sub_nonneg.mpr hcq) (sq_nonneg y)
      nlinarith only [hp]
    have hBcurve : 2 * D * c ^ 2 * y ^ 2 * Real.exp (-c * y ^ 2) ≤
        deriv (deriv B) y := by
      rw [hBdd]
      have hp := mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD.le) hc.le)
        (mul_nonneg (sub_nonneg.mpr hcy) (Real.exp_pos (-c * y ^ 2)).le)
      nlinarith only [hp]
    calc
      deriv (deriv g) y = 2 * U.2 y * U.1 y ^ 2 := by rw [hgdd, hU.2.2.2.1]
      _ ≤ 2 * U.2 y * (Real.exp (4 * q) * Real.exp (-q * y ^ 2)) :=
        mul_le_mul_of_nonneg_left hΦsq (mul_nonneg (by norm_num) (hs y).2.2.2.1.le)
      _ ≤ 2 * (G + 2 * (-y)) * (Real.exp (4 * q) * Real.exp (-q * y ^ 2)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hΓupper y hy) (by norm_num))
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ ≤ 2 * ((G + 2) * y ^ 2) * (Real.exp (4 * q) * Real.exp (-q * y ^ 2)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly (by norm_num))
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ ≤ 2 * ((G + 2) * y ^ 2) * (Real.exp (4 * q) * Real.exp (-c * y ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
          (mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hG]) (sq_nonneg y)))
      _ = 2 * D * c ^ 2 * y ^ 2 * Real.exp (-c * y ^ 2) := by
        calc
          _ = 2 * ((G + 2) * Real.exp (4 * q)) * y ^ 2 * Real.exp (-c * y ^ 2) := by ring
          _ = 2 * (D * c ^ 2) * y ^ 2 * Real.exp (-c * y ^ 2) := by rw [hDc]
          _ = _ := by ring
      _ ≤ deriv (deriv B) y := hBcurve
  have hcomp := InterfaceAffinePhaseBounds.le_of_second_deriv_le_tendsto_zero_left
    hg hB hcurve hgleft hBleft
  intro y hy
  exact ⟨InterfaceLeftGaussian.affine_remainder_nonneg hU y, hcomp y hy⟩

end GiantVortex.InterfaceGaugeGaussian

end
