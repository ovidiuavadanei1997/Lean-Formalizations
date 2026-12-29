module

public import GiantVortex.Frozen.InterfaceSolutionV1
import GiantVortex.CHMOGaugePositivity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict signs of an actual weak compact limit

The supplied profiles satisfy the literal equations, scalar half height,
the weak range and derivative signs, and zero Hamiltonian at zero. No end
condition or finite affine intercept is an input. The proof uses finite
energy comparisons and local extrema; it does not invoke interface BVP
existence or uniqueness, whose endpoint hypotheses are not available here.

-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.InterfaceCompactLimitSigns

private theorem right_zero_of_double_zero {f : ℝ → ℝ} {C a b : ℝ}
    (hC : 0 < C) (hab : a ≤ b) (hf : ContDiff ℝ 2 f)
    (hnonneg : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hprime : ∀ x ∈ Icc a b, 0 ≤ deriv f x)
    (hcurve : ∀ x ∈ Icc a b, deriv (deriv f) x ≤ C * f x)
    (ha : f a = 0) (hda : deriv f a = 0) : f b = 0 := by
  let E : ℝ → ℝ := fun x => (deriv f x) ^ 2 - C * f x ^ 2
  have hfd := hf.differentiable (by norm_num)
  have hEd : ∀ x, HasDerivAt E
      (2 * deriv f x * (deriv (deriv f) x - C * f x)) x := by
    intro x
    have h := ((hf.differentiable_deriv_two x).hasDerivAt.pow 2).sub
      (((hfd x).hasDerivAt.pow 2).const_mul C)
    change HasDerivAt (fun t => (deriv f t) ^ 2 - C * f t ^ 2)
      (2 * deriv f x * (deriv (deriv f) x - C * f x)) x
    convert h using 1
    ring
  have hEdiff : Differentiable ℝ E := fun x => (hEd x).differentiableAt
  have hEanti : AntitoneOn E (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      hEdiff.continuous.continuousOn hEdiff.differentiableOn
    intro x hx
    rw [(hEd x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (hprime x (interior_subset hx)))
      (sub_nonpos.mpr (hcurve x (interior_subset hx)))
  have hEbound : ∀ x ∈ Icc a b, (deriv f x) ^ 2 ≤ C * f x ^ 2 := by
    intro x hx
    have h := hEanti ⟨le_rfl, hab⟩ hx hx.1
    dsimp only [E] at h
    rw [ha, hda] at h
    nlinarith only [h]
  let q : ℝ := Real.sqrt C
  have hq : 0 < q := Real.sqrt_pos.mpr hC
  have hq2 : q ^ 2 = C := Real.sq_sqrt hC.le
  have hvelocity : ∀ x ∈ Icc a b, deriv f x ≤ q * f x := by
    intro x hx
    apply le_of_sq_le_sq ?_ (mul_nonneg hq.le (hnonneg x hx))
    rw [mul_pow, hq2]
    exact hEbound x hx
  let w : ℝ → ℝ := fun x => Real.exp (-q * x) * f x
  have hwd : ∀ x, HasDerivAt w
      (Real.exp (-q * x) * (deriv f x - q * f x)) x := by
    intro x
    have h := (((hasDerivAt_id x).const_mul (-q)).exp).fun_mul (hfd x).hasDerivAt
    simp only [id_eq, mul_one] at h
    change HasDerivAt (fun t => Real.exp (-q * t) * f t)
      (Real.exp (-q * x) * (deriv f x - q * f x)) x
    convert h using 1
    ring
  have hwdiff : Differentiable ℝ w := fun x => (hwd x).differentiableAt
  have hwanti : AntitoneOn w (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      hwdiff.continuous.continuousOn hwdiff.differentiableOn
    intro x hx
    rw [(hwd x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hvelocity x (interior_subset hx)))
  have hwba := hwanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [w] at hwba
  rw [ha, mul_zero] at hwba
  have hfb : f b ≤ 0 := nonpos_of_mul_nonpos_right hwba (Real.exp_pos _)
  exact le_antisymm hfb (hnonneg b ⟨hab, le_rfl⟩)

private theorem gauge_eq_zero_of_one_zero {Φ Γ : ℝ → ℝ}
    (hΓ : ContDiff ℝ 2 Γ) (hΦrange : ∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1)
    (hΓnonneg : ∀ x, 0 ≤ Γ x) (hΓprime : ∀ x, deriv Γ x ≤ 0)
    (hΓode : ∀ x, deriv (deriv Γ) x = 2 * Γ x * Φ x ^ 2)
    {c : ℝ} (hc : Γ c = 0) : ∀ x, Γ x = 0 := by
  have hm : IsLocalMin Γ c := by
    apply Eventually.of_forall
    intro x
    rw [hc]
    exact hΓnonneg x
  have hdc : deriv Γ c = 0 := hm.deriv_eq_zero
  have hanti : Antitone Γ :=
    antitone_of_deriv_nonpos (hΓ.differentiable (by norm_num)) hΓprime
  let g : ℝ → ℝ := fun x => Γ (-x)
  have hg : ContDiff ℝ 2 g := hΓ.comp contDiff_id.neg
  have hgd (x : ℝ) : deriv g x = -deriv Γ (-x) := by
    change deriv (fun t => Γ (-t)) x = -deriv Γ (-x)
    exact deriv_comp_neg Γ x
  have hgdd (x : ℝ) : deriv (deriv g) x = deriv (deriv Γ) (-x) := by
    have hd : deriv g = fun t => -deriv Γ (-t) := funext hgd
    rw [hd]
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
  intro x
  by_cases hcx : c ≤ x
  · exact le_antisymm (by simpa only [hc] using hanti hcx) (hΓnonneg x)
  · have hxc : x ≤ c := (lt_of_not_ge hcx).le
    have hz : g (-x) = 0 := by
      apply right_zero_of_double_zero (C := 2) (a := -c)
        (by norm_num) (by linarith only [hxc]) hg
      · intro t _
        exact hΓnonneg (-t)
      · intro t _
        rw [hgd]
        exact neg_nonneg.mpr (hΓprime (-t))
      · intro t _
        rw [hgdd, hΓode]
        have hsq : Φ (-t) ^ 2 ≤ 1 := by
          nlinarith only [(hΦrange (-t)).1, (hΦrange (-t)).2,
            mul_nonneg (hΦrange (-t)).1 (sub_nonneg.mpr (hΦrange (-t)).2)]
        change 2 * Γ (-t) * Φ (-t) ^ 2 ≤ 2 * Γ (-t)
        nlinarith only [mul_nonneg (hΓnonneg (-t)) (sub_nonneg.mpr hsq)]
      · simpa only [g, neg_neg] using hc
      · rw [hgd, neg_neg, hdc, neg_zero]
    simpa only [g, neg_neg] using hz

/-- Weak compact-limit data force all six strict qualitative signs, with
no infinite-end or affine-normalization premise and with energy only at zero. -/
theorem strict_signs_of_weak_data {β : Ioo (0 : ℝ) 4} {Φ Γ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hΦode : ∀ x, deriv (deriv Φ) x =
      Γ x ^ 2 * Φ x + (β : ℝ) * Φ x * (Φ x ^ 2 - 1))
    (hΓode : ∀ x, deriv (deriv Γ) x = 2 * Γ x * Φ x ^ 2)
    (hhalf : Φ 0 = 1 / 2)
    (hΦrange : ∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) (hΦprime : ∀ x, 0 ≤ deriv Φ x)
    (hΓnonneg : ∀ x, 0 ≤ Γ x) (hΓprime : ∀ x, deriv Γ x ≤ 0)
    (hH : (deriv Φ 0) ^ 2 + (1 / 2 : ℝ) * (deriv Γ 0) ^ 2 =
      Γ 0 ^ 2 * Φ 0 ^ 2 + ((β : ℝ) / 2) * (1 - Φ 0 ^ 2) ^ 2) :
    ∀ x, 0 < Φ x ∧ Φ x < 1 ∧ 0 < deriv Φ x ∧ 0 < Γ x ∧
      deriv Γ x < 0 ∧ 0 < deriv (deriv Γ) x := by
  have hΦd := hΦ.differentiable (by norm_num)
  have hΓd := hΓ.differentiable (by norm_num)
  have hΦmono : Monotone Φ := monotone_of_deriv_nonneg hΦd hΦprime
  have hΓanti : Antitone Γ := antitone_of_deriv_nonpos hΓd hΓprime
  have hΓpos : ∀ x, 0 < Γ x := by
    intro c
    by_contra hn
    have hczero : Γ c = 0 := le_antisymm (le_of_not_gt hn) (hΓnonneg c)
    have hzero := gauge_eq_zero_of_one_zero hΓ hΦrange hΓnonneg hΓprime hΓode hczero
    have hΓzero : Γ = fun _ => 0 := funext hzero
    have hΓd0 : deriv Γ 0 = 0 := by rw [hΓzero]; simp only [deriv_const]
    have hΓ0 : Γ 0 = 0 := hzero 0
    have hH0 := hH
    rw [hhalf, hΓ0, hΓd0] at hH0
    have hvpos : 0 < deriv Φ 0 := by
      nlinarith only [hH0, β.property.1, hΦprime 0]
    have hconcave : ∀ x, deriv (deriv Φ) x ≤ 0 := by
      intro x
      rw [hΦode, hzero x]
      have hsq : Φ x ^ 2 ≤ 1 := by
        nlinarith only [(hΦrange x).1, (hΦrange x).2,
          mul_nonneg (hΦrange x).1 (sub_nonneg.mpr (hΦrange x).2)]
      have hp := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg β.property.1.le (hΦrange x).1) (sub_nonpos.mpr hsq)
      simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, zero_add] using hp
    have hvanti : Antitone (deriv Φ) :=
      antitone_of_deriv_nonpos hΦ.differentiable_deriv_two hconcave
    have hx : -(1 / deriv Φ 0) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hsec := (convex_Iic (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
      hΦ.continuous.continuousOn hΦd.differentiableOn
      (C := deriv Φ 0) (fun y hy => by
        have hy0 : y ∈ Iic (0 : ℝ) :=
          (show interior (Iic (0 : ℝ)) ⊆ Iic (0 : ℝ) from interior_subset) hy
        exact hvanti hy0)
      (-(1 / deriv Φ 0)) hx 0 le_rfl (by linarith only [hx])
    have hmul : deriv Φ 0 * (0 - -(1 / deriv Φ 0)) = 1 := by
      field_simp [hvpos.ne']
      ring
    rw [hmul, hhalf] at hsec
    linarith only [hsec, (hΦrange (-(1 / deriv Φ 0))).1]
  have hΦpos : ∀ x, 0 < Φ x := by
    intro c
    by_contra hn
    have hc : Φ c = 0 := le_antisymm (le_of_not_gt hn) (hΦrange c).1
    have hcneg : c < 0 := by
      by_contra hn'
      have hm := hΦmono (le_of_not_gt hn')
      rw [hhalf, hc] at hm
      norm_num at hm
    have hm : IsLocalMin Φ c := by
      apply Eventually.of_forall
      intro y
      rw [hc]
      exact (hΦrange y).1
    have hdc : deriv Φ c = 0 := hm.deriv_eq_zero
    have hz : Φ 0 = 0 := by
      apply right_zero_of_double_zero (C := Γ c ^ 2 + 1) (a := c)
        (by positivity) hcneg.le hΦ
      · intro t _
        exact (hΦrange t).1
      · intro t _
        exact hΦprime t
      · intro t ht
        have hΓle : Γ t ≤ Γ c := hΓanti ht.1
        have hΓsq : Γ t ^ 2 ≤ Γ c ^ 2 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hΓle)
            (add_nonneg (hΓnonneg c) (hΓnonneg t))]
        have hΦsq : Φ t ^ 2 ≤ 1 := by
          nlinarith only [(hΦrange t).1, (hΦrange t).2,
            mul_nonneg (hΦrange t).1 (sub_nonneg.mpr (hΦrange t).2)]
        have hp := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg β.property.1.le (hΦrange t).1) (sub_nonpos.mpr hΦsq)
        have hg := mul_nonneg (sub_nonneg.mpr hΓsq) (hΦrange t).1
        rw [hΦode]
        nlinarith only [hp, hg, (hΦrange t).1]
      · exact hc
      · exact hdc
    rw [hhalf] at hz
    norm_num at hz
  have hΓcurv : ∀ x, 0 < deriv (deriv Γ) x := by
    intro x
    rw [hΓode]
    exact mul_pos (mul_pos (by norm_num) (hΓpos x)) (sq_pos_of_pos (hΦpos x))
  have hΓstrict : ∀ x, deriv Γ x < 0 := by
    intro c
    by_contra hn
    have hc : deriv Γ c = 0 := le_antisymm (hΓprime c) (le_of_not_gt hn)
    have hm : IsLocalMax (deriv Γ) c := by
      apply Eventually.of_forall
      intro y
      rw [hc]
      exact hΓprime y
    exact (hΓcurv c).ne' hm.deriv_eq_zero
  have hΦstrict : ∀ x, 0 < deriv Φ x := by
    intro c
    by_contra hn
    have hc : deriv Φ c = 0 := le_antisymm (le_of_not_gt hn) (hΦprime c)
    have hm : IsLocalMin (deriv Φ) c := by
      apply Eventually.of_forall
      intro y
      rw [hc]
      exact hΦprime y
    have hnonneg : 0 ≤ deriv (deriv (deriv Φ)) c :=
      CHMOGauge.second_deriv_nonneg_of_localMin hm
        hΦ.differentiable_deriv_two.continuous.continuousAt
    have hddeq : deriv (deriv Φ) = fun t =>
        Γ t ^ 2 * Φ t + (β : ℝ) * Φ t * (Φ t ^ 2 - 1) := funext hΦode
    have h := (((hΓd c).hasDerivAt.pow 2).fun_mul (hΦd c).hasDerivAt).fun_add
      (((hΦd c).hasDerivAt.const_mul (β : ℝ)).fun_mul
        (((hΦd c).hasDerivAt.pow 2).sub_const 1))
    have hthird : deriv (deriv (deriv Φ)) c =
        2 * Γ c * deriv Γ c * Φ c := by
      rw [hddeq]
      calc
        _ = ((2 * Γ c ^ (2 - 1) * deriv Γ c) * Φ c + Γ c ^ 2 * deriv Φ c) +
            (((β : ℝ) * deriv Φ c) * (Φ c ^ 2 - 1) +
              (β : ℝ) * Φ c * (2 * Φ c ^ (2 - 1) * deriv Φ c)) := h.deriv
        _ = _ := by rw [hc]; ring
    rw [hthird] at hnonneg
    have hneg : 2 * Γ c * deriv Γ c * Φ c < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (hΓpos c)) (hΓstrict c)) (hΦpos c)
    exact hneg.not_ge hnonneg
  have hΦlt : ∀ x, Φ x < 1 := by
    intro c
    by_contra hn
    have hc : Φ c = 1 := le_antisymm (hΦrange c).2 (le_of_not_gt hn)
    have hm : IsLocalMax Φ c := by
      apply Eventually.of_forall
      intro y
      rw [hc]
      exact (hΦrange y).2
    exact (hΦstrict c).ne' hm.deriv_eq_zero
  intro x
  exact ⟨hΦpos x, hΦlt x, hΦstrict x, hΓpos x, hΓstrict x, hΓcurv x⟩

end GiantVortex.InterfaceCompactLimitSigns

end
