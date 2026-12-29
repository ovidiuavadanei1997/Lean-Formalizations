module

public import GiantVortex.MidpointGaussian
import GiantVortex.CHMOAffineNormal
import GiantVortex.InterfaceReverseScaling
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normal end of a midpoint limit. The only lower slope bound is the
one inherited pointwise. Gaussian comparison gives the vanishing mixed
product, and the conserved Hamiltonian selects the critical slope. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.Midpoint

private theorem scalar_zero {Φ Γ : ℝ → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hΓeq : ∀ x, deriv (deriv Γ) x = 2 * Γ x * Φ x ^ 2)
    (hΦpos : ∀ x, 0 < Φ x) (hΦprime : ∀ x, 0 < deriv Φ x)
    (hΓpos : ∀ x, 0 < Γ x)
    (hΓprime : ∀ x, -2 ≤ deriv Γ x ∧ deriv Γ x < 0) :
    Tendsto Φ atBot (𝓝 0) := by
  let L : ℝ := ⨅ x, Φ x
  have hb : BddBelow (range Φ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (hΦpos x).le⟩
  have hL : Tendsto Φ atBot (𝓝 L) :=
    tendsto_atBot_ciInf (strictMono_of_deriv_pos hΦprime).monotone hb
  have hn : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun x => (hΦpos x).le)
  suffices L = 0 by rwa [← this]
  by_contra hne
  have hK : 0 < 2 * Γ 0 * L ^ 2 :=
    mul_pos (mul_pos (by norm_num) (hΓpos _)) (sq_pos_of_ne_zero hne)
  let K := 2 * Γ 0 * L ^ 2
  have hlow (x : ℝ) (hx : x ≤ 0) : K ≤ deriv (deriv Γ) x := by
    have hg : Γ 0 ≤ Γ x := (antitone_of_deriv_nonpos
      (hΓ.differentiable (by norm_num)) (fun t => (hΓprime t).2.le)) hx
    have hf : L ≤ Φ x := ciInf_le hb x
    rw [hΓeq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num))
      ((sq_le_sq₀ hn (hΦpos x).le).mpr hf) (sq_nonneg _)
      (mul_nonneg (by norm_num) (hΓpos _).le)
  have ht : -(3 / K) ≤ 0 := neg_nonpos.mpr (div_nonneg (by norm_num) hK.le)
  have h := (convex_Iic (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    hΓ.differentiable_deriv_two.continuous.continuousOn
    hΓ.differentiable_deriv_two.differentiableOn
    (C := K) (fun x hx => hlow x (show x ∈ Iic (0 : ℝ) from interior_subset hx))
    (-(3 / K)) ht 0 le_rfl ht
  rw [zero_sub, neg_neg, mul_div_cancel₀ _ (show K ≠ 0 from hK.ne')] at h
  linarith only [h, (hΓprime 0).2, (hΓprime (-(3 / K))).1]

private theorem mixed_decay {β : Ioo (0 : ℝ) 4} {Φ Γ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hΦeq : ∀ x, deriv (deriv Φ) x =
      Γ x ^ 2 * Φ x + (β : ℝ) * Φ x * (Φ x ^ 2 - 1))
    (hΦrange : ∀ x, 0 < Φ x ∧ Φ x < 1)
    (hΓpos : ∀ x, 0 < Γ x) (hΓprime : ∀ x, -2 ≤ deriv Γ x ∧ deriv Γ x < 0)
    (hconv : ∀ x, 0 < deriv (deriv Γ) x) :
    ∀ᶠ x in atTop, Γ (-x) * Φ (-x) ≤ (Γ 0 + 2) * Real.exp (-x) ∧
      0 ≤ deriv (deriv Φ) (-x) := by
  let c := -deriv Γ 0
  have hc : 0 < c := neg_pos.mpr (hΓprime 0).2
  have hgd := hΓ.differentiable (by norm_num)
  have hm := (strictMono_of_deriv_pos hconv).monotone
  have hgl (x : ℝ) (hx : 0 ≤ x) : c * x ≤ Γ (-x) := by
    have h := (convex_Iic (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
      hΓ.continuous.continuousOn hgd.differentiableOn
      (C := deriv Γ 0) (fun t ht => hm (show t ∈ Iic (0 : ℝ) from interior_subset ht))
      (-x) (neg_nonpos.mpr hx) 0 le_rfl (neg_nonpos.mpr hx)
    dsimp only [c]
    linarith only [h, hΓpos 0]
  have hgu (x : ℝ) (hx : 0 ≤ x) : Γ (-x) ≤ (Γ 0 + 2) * Real.exp x := by
    have h := convex_univ.mul_sub_le_image_sub_of_le_deriv
      hΓ.continuous.continuousOn hgd.differentiableOn
      (C := -2) (fun t _ => (hΓprime t).1)
      (-x) (mem_univ _) 0 (mem_univ _) (neg_nonpos.mpr hx)
    have he := Real.add_one_le_exp x
    have hp := mul_le_mul_of_nonneg_left (show 1 ≤ Real.exp x by linarith only [he, hx])
      (hΓpos 0).le
    linarith only [h, he, hp]
  let X := max 0 (4 / c)
  have hX : 0 ≤ X := le_max_left _ _
  have hgauss := scalar_gaussian hc hΦ hΦeq hΦrange hgl
  filter_upwards [eventually_ge_atTop (2 * X), eventually_ge_atTop (16 / c)] with x hx hcx
  have hx0 : 0 ≤ x := by linarith only [hX, hx]
  have hxX : X ≤ x := by linarith only [hX, hx]
  have hlarge : 16 ≤ c * x := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hcx
  constructor
  · have hs : X ^ 2 ≤ x ^ 2 / 2 := by nlinarith only [hX, hx]
    have hexp : -(c / 2) * (x ^ 2 - X ^ 2) / 2 ≤ -2 * x := by
      nlinarith only [mul_le_mul_of_nonneg_left hs hc.le,
        mul_le_mul_of_nonneg_right hlarge hx0]
    have hb := (hgauss x hxX).trans (Real.exp_le_exp.mpr hexp)
    calc
      _ ≤ ((Γ 0 + 2) * Real.exp x) * Real.exp (-2 * x) :=
        mul_le_mul (hgu x hx0) hb (hΦrange (-x)).1.le
          ((hΓpos (-x)).le.trans (hgu x hx0))
      _ = _ := by rw [mul_assoc, ← Real.exp_add, show x + -2 * x = -x by ring]
  · have hs : (β : ℝ) ≤ Γ (-x) ^ 2 := by
      nlinarith only [β.property.2, hlarge, hgl x hx0]
    have h₁ := mul_le_mul_of_nonneg_right hs (hΦrange (-x)).1.le
    have h₂ := mul_nonneg (mul_nonneg β.property.1.le (hΦrange (-x)).1.le)
      (sq_nonneg (Φ (-x)))
    rw [hΦeq]
    nlinarith only [h₁, h₂]

/-- The slope and finite intercept of any strict midpoint limit, with no
prescribed affine asymptote. The curvature estimate is integrated twice. -/
theorem normal_end {β : Ioo (0 : ℝ) 4} {Φ Γ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hΦeq : ∀ x, deriv (deriv Φ) x =
      Γ x ^ 2 * Φ x + (β : ℝ) * Φ x * (Φ x ^ 2 - 1))
    (hΓeq : ∀ x, deriv (deriv Γ) x = 2 * Γ x * Φ x ^ 2)
    (hs : ∀ x, 0 < Φ x ∧ Φ x < 1 ∧ 0 < deriv Φ x ∧ 0 < Γ x ∧
      deriv Γ x < 0 ∧ 0 < deriv (deriv Γ) x)
    (hl : ∀ x, -Real.sqrt (β : ℝ) ≤ deriv Γ x)
    (hH : ∀ x, (deriv Φ x) ^ 2 + (1 / 2 : ℝ) * (deriv Γ x) ^ 2 =
      Γ x ^ 2 * Φ x ^ 2 + ((β : ℝ) / 2) * (1 - Φ x ^ 2) ^ 2) :
    Tendsto Φ atBot (𝓝 0) ∧ Tendsto (deriv Γ) atBot (𝓝 (-Real.sqrt (β : ℝ))) ∧
      ∃ b : ℝ, Tendsto (fun y => Γ y + Real.sqrt (β : ℝ) * y) atBot (𝓝 b) := by
  let d : ℝ := ⨅ x, deriv Γ x
  have hb : BddBelow (range (deriv Γ)) :=
    ⟨-Real.sqrt (β : ℝ), by rintro _ ⟨x, rfl⟩; exact hl x⟩
  have hd : Tendsto (deriv Γ) atBot (𝓝 d) := tendsto_atBot_ciInf
    (strictMono_of_deriv_pos fun x => (hs x).2.2.2.2.2).monotone hb
  have hdneg : d < 0 := (ciInf_le hb 0).trans_lt (hs 0).2.2.2.2.1
  have hroot : Real.sqrt (β : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [β.property.2]⟩
  have hΓp (x : ℝ) : -2 ≤ deriv Γ x ∧ deriv Γ x < 0 :=
    ⟨(neg_le_neg hroot).trans (hl x), (hs x).2.2.2.2.1⟩
  have hΦ0 := scalar_zero hΓ hΓeq (fun x => (hs x).1) (fun x => (hs x).2.2.1)
    (fun x => (hs x).2.2.2.1) hΓp
  have hdecay := mixed_decay hΦ hΓ hΦeq (fun x => ⟨(hs x).1, (hs x).2.1⟩)
    (fun x => (hs x).2.2.2.1) hΓp (fun x => (hs x).2.2.2.2.2)
  have hΦp : Tendsto (deriv (fun x => Φ (-x))) atTop (𝓝 0) := by
    apply tendsto_deriv_of_affine_of_eventually_nonneg_second (fun t => Φ (-t)) 0 0
      (hΦ.comp contDiff_id.neg)
    · simpa only [zero_mul, zero_add, sub_zero, Function.comp_def] using
        hΦ0.comp tendsto_neg_atTop_atBot
    · filter_upwards [hdecay] with x hx
      rw [second_reflect]
      exact hx.2
  have hp : Tendsto (fun x => Γ (-x) * Φ (-x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun x => (Γ 0 + 2) * Real.exp (-x))
    · filter_upwards [hdecay] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hs (-x)).2.2.2.1 (hs (-x)).1)]
      exact hx.1
    · simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (Γ 0 + 2)
  have hLH := (hΦp.pow 2).add (((hd.comp tendsto_neg_atTop_atBot).pow 2).const_mul
    (1 / 2 : ℝ))
  have hRH := (hp.pow 2).add ((((hΦ0.comp tendsto_neg_atTop_atBot).pow 2).const_sub
    1).pow 2 |>.const_mul ((β : ℝ) / 2))
  have hsq : d ^ 2 = (β : ℝ) := by
    have H := tendsto_nhds_unique_of_eventuallyEq hLH hRH
      (Eventually.of_forall fun x => by
        simp only [Function.comp_apply, deriv_comp_neg, neg_sq, mul_pow]
        exact hH (-x))
    nlinarith only [H]
  have hdval : -d = Real.sqrt (β : ℝ) := by
    rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hdneg]
  have hgd : Tendsto (deriv (fun x => Γ (-x))) atTop (𝓝 (Real.sqrt (β : ℝ))) := by
    rw [← hdval]
    exact (hd.comp tendsto_neg_atTop_atBot).neg.congr'
      (Eventually.of_forall fun x => (deriv_comp_neg Γ x).symm)
  obtain ⟨a, ha⟩ := eventually_atTop.mp hdecay
  have hcurv (x : ℝ) (hx : a ≤ x) :
      |deriv (deriv (fun t => Γ (-t))) x| ≤ 2 * (Γ 0 + 2) * Real.exp (-1 * x) := by
    rw [second_reflect, abs_of_pos (hs (-x)).2.2.2.2.2, hΓeq, neg_one_mul]
    have hmul := mul_le_of_le_one_right
      (mul_pos (hs (-x)).2.2.2.1 (hs (-x)).1).le (hs (-x)).2.1.le
    nlinarith only [hmul, (ha x hx).1]
  obtain ⟨b, hb'⟩ := CHMO.exists_affine_limit_of_exp_second_deriv_bound
    (by norm_num : (0 : ℝ) < 1)
    (show ContDiff ℝ 2 (fun t => Γ (-t)) from hΓ.comp contDiff_id.neg) hgd hcurv
  refine ⟨hΦ0, by rwa [← hdval, neg_neg], b, ?_⟩
  simpa only [Function.comp_def, neg_neg, mul_neg, sub_neg_eq_add] using
    hb'.comp tendsto_neg_atBot_atTop

end GiantVortex.Midpoint

end
