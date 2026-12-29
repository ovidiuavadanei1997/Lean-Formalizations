module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set

namespace GiantVortex.InterfaceCauchyBounds

private theorem quadratic_lower_bound {f : ℝ → ℝ} {C t : ℝ}
    (hf : ContDiff ℝ 2 f) (ht : 0 ≤ t)
    (hsecond : ∀ x ∈ Icc 0 t, C ≤ deriv (deriv f) x) :
    f 0 + deriv f 0 * t + C / 2 * t ^ 2 ≤ f t := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hddf : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hfirst : ∀ x ∈ Icc 0 t, C * x ≤ deriv f x - deriv f 0 := by
    intro x hx
    have h := (convex_Icc (0 : ℝ) t).mul_sub_le_image_sub_of_le_deriv
      hddf.continuous.continuousOn hddf.differentiableOn
      (fun y hy => hsecond y (interior_subset hy))
      0 ⟨le_rfl, ht⟩ x hx hx.1
    simpa only [sub_zero] using h
  let g : ℝ → ℝ := fun x => f x - C / 2 * x ^ 2
  have hgd : ∀ x : ℝ, HasDerivAt g (deriv f x - C * x) x := by
    intro x
    convert (hdf x).hasDerivAt.sub (((hasDerivAt_id x).pow 2).const_mul (C / 2)) using 1
    · rfl
    · simp only [id_eq]
      ring
  have hdiff : Differentiable ℝ g := fun x => (hgd x).differentiableAt
  have h := (convex_Icc (0 : ℝ) t).mul_sub_le_image_sub_of_le_deriv
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (C := deriv f 0)
    (fun x hx => by
      rw [(hgd x).deriv]
      linarith only [hfirst x (interior_subset hx)])
    0 ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
  dsimp only [g] at h
  nlinarith only [h]

/-- The gauge value at scalar half height is bounded using only the scalar
equation, the global signs, and the lower gauge-slope bound. -/
theorem gauge_at_half_height_le (β B : ℝ) (Φ Γ : ℝ → ℝ)
    (hβ : 0 < β) (hβB : β ≤ B)
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hode : ∀ x, deriv (deriv Φ) x =
      Γ x ^ 2 * Φ x + β * Φ x * (Φ x ^ 2 - 1))
    (hhalf : Φ 0 = 1 / 2)
    (hΦrange : ∀ x, 0 < Φ x ∧ Φ x < 1)
    (hΦprime : ∀ x, 0 ≤ deriv Φ x)
    (hΓpos : ∀ x, 0 < Γ x)
    (hΓprime : ∀ x, -Real.sqrt B ≤ deriv Γ x) :
    Γ 0 ≤ 16 * (B + 1) := by
  have hB : 0 ≤ B := hβ.le.trans hβB
  have hroot : Real.sqrt B ≤ B + 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith only [hB], by nlinarith only [hB, sq_nonneg B]⟩
  have hΦmono : Monotone Φ :=
    monotone_of_deriv_nonneg (hΦ.differentiable (by norm_num)) hΦprime
  by_contra hbound
  let G : ℝ := Γ 0
  have hlarge : 16 * (B + 1) < G := lt_of_not_ge hbound
  have hG : 0 < G := hΓpos 0
  have hGne : G ≠ 0 := hG.ne'
  have hK : 0 ≤ 16 * (B + 1) := by positivity
  have hGsq : (16 * (B + 1)) ^ 2 ≤ G ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hlarge.le) (add_nonneg hG.le hK)
    nlinarith only [hprod]
  have hGsqB : 16 * B ≤ G ^ 2 := by
    nlinarith only [hGsq, hB, sq_nonneg B]
  have hGsqroot : 16 * Real.sqrt B ≤ G ^ 2 := by
    nlinarith only [hGsq, hroot, hB, sq_nonneg B]
  have hΓlower : ∀ x : ℝ, 0 ≤ x → G - Real.sqrt B * x ≤ Γ x := by
    intro x hx
    have h := convex_univ.mul_sub_le_image_sub_of_le_deriv
      hΓ.continuous.continuousOn (hΓ.differentiable (by norm_num)).differentiableOn
      (fun y _ => hΓprime y) 0 (mem_univ _) x (mem_univ _) hx
    dsimp only [G]
    nlinarith only [h]
  have hT : 0 ≤ 8 / G := by positivity
  have hΓhalf : ∀ x ∈ Icc 0 (8 / G), G / 2 ≤ Γ x := by
    intro x hx
    have hxG : x * G ≤ 8 := (le_div_iff₀ hG).mp hx.2
    have h₁ := mul_le_mul_of_nonneg_left hxG hG.le
    have h₂ := mul_le_mul_of_nonneg_right hGsqroot hx.1
    have hslope : Real.sqrt B * x ≤ G / 2 := by
      nlinarith only [h₁, h₂]
    linarith only [hΓlower x hx.1, hslope]
  have hsecond : ∀ x ∈ Icc 0 (8 / G), G ^ 2 / 16 ≤ deriv (deriv Φ) x := by
    intro x hx
    have hscalarhalf : 1 / 2 ≤ Φ x := by
      rw [← hhalf]
      exact hΦmono hx.1
    have hΓsquare : G ^ 2 / 4 ≤ Γ x ^ 2 := by
      have h := mul_nonneg (sub_nonneg.mpr (hΓhalf x hx))
        (add_nonneg (hΓpos x).le (by positivity : 0 ≤ G / 2))
      nlinarith only [h]
    have hproduct := mul_nonneg (sq_nonneg (Γ x)) (sub_nonneg.mpr hscalarhalf)
    have hβΦ : β * Φ x ≤ B := by
      have h := mul_le_mul_of_nonneg_left (hΦrange x).2.le hβ.le
      nlinarith only [h, hβB]
    have hpotential := mul_nonneg (mul_nonneg hβ.le (hΦrange x).1.le)
      (sq_nonneg (Φ x))
    rw [hode]
    nlinarith only [hΓsquare, hproduct, hβΦ, hpotential, hGsqB]
  have hquadratic := quadratic_lower_bound hΦ hT hsecond
  have hconstant : (G ^ 2 / 16) / 2 * (8 / G) ^ 2 = 2 := by
    field_simp [hGne]
    norm_num
  have hnonneg : 0 ≤ deriv Φ 0 * (8 / G) := mul_nonneg (hΦprime 0) hT
  rw [hhalf, hconstant] at hquadratic
  linarith only [hquadratic, hnonneg, (hΦrange (8 / G)).2]

/-- The actual zero Hamiltonian at the same half-height point controls the
scalar velocity as well. The gauge velocity retains its stated slope bound. -/
theorem cauchy_data_at_half_height_le (β B : ℝ) (Φ Γ : ℝ → ℝ)
    (hβ : 0 < β) (hβB : β ≤ B)
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hode : ∀ x, deriv (deriv Φ) x =
      Γ x ^ 2 * Φ x + β * Φ x * (Φ x ^ 2 - 1))
    (hhalf : Φ 0 = 1 / 2)
    (hΦrange : ∀ x, 0 < Φ x ∧ Φ x < 1)
    (hΦprime : ∀ x, 0 ≤ deriv Φ x)
    (hΓpos : ∀ x, 0 < Γ x)
    (hΓprime : ∀ x, -Real.sqrt B ≤ deriv Γ x)
    (hΓprime_upper : deriv Γ 0 ≤ 0)
    (hH : (deriv Φ 0) ^ 2 + (deriv Γ 0) ^ 2 / 2 -
      Γ 0 ^ 2 * Φ 0 ^ 2 - β / 2 * (1 - Φ 0 ^ 2) ^ 2 = 0) :
    Γ 0 ≤ 16 * (B + 1) ∧
      |deriv Φ 0| ≤ 16 * (B + 1) ∧ |deriv Γ 0| ≤ Real.sqrt B := by
  have hG := gauge_at_half_height_le β B Φ Γ hβ hβB hΦ hΓ hode
    hhalf hΦrange hΦprime hΓpos hΓprime
  have hB : 0 ≤ B := hβ.le.trans hβB
  have hK : 0 ≤ 16 * (B + 1) := by positivity
  have hΓsquare : Γ 0 ^ 2 ≤ (16 * (B + 1)) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hG) (add_nonneg hK (hΓpos 0).le)
    nlinarith only [hp]
  rw [hhalf] at hH
  have hΦsq : (deriv Φ 0) ^ 2 ≤ (16 * (B + 1)) ^ 2 := by
    nlinarith only [hH, hΓsquare, sq_nonneg (deriv Γ 0), hβB, hB, sq_nonneg B]
  have hΦbound : |deriv Φ 0| ≤ 16 * (B + 1) := by
    rw [abs_le]
    constructor
    · linarith only [hΦprime 0, hK]
    · nlinarith only [hΦsq, hΦprime 0, hK]
  exact ⟨hG, hΦbound, abs_le.mpr ⟨hΓprime 0,
    hΓprime_upper.trans (Real.sqrt_nonneg B)⟩⟩

end GiantVortex.InterfaceCauchyBounds

end
