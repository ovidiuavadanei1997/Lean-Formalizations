module

public import GiantVortex.Frozen.InterfaceTheoremV1
public import GiantVortex.InterfaceCauchyBounds
public import GiantVortex.CHMOExponentialBarrier
public import GiantVortex.CHMOGermTranslation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-order right tails measured from scalar half height

This ordinary conditional estimate concerns an arbitrary supplied literal
interface BVP pair. The joint interface theorem transfers its actual seven
signs and zero Hamiltonian to this same pair by unrestricted uniqueness.
The conclusion uses distance from the supplied scalar half-height point;
it does not assert a parameter family, affine-phase uniformity, higher
derivative tails, or parameter continuity.

-/

public section

open Set

namespace GiantVortex.InterfaceRightTailBounds

private theorem second_deriv_one_sub_add_two_sq {Φ Γ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ) (x : ℝ) :
    deriv (deriv (fun t => 1 - Φ t + 2 * Γ t ^ 2)) x =
      -deriv (deriv Φ) x + 4 * (deriv Γ x) ^ 2 +
        4 * Γ x * deriv (deriv Γ) x := by
  have hΦd := hΦ.differentiable (by norm_num)
  have hΓd := hΓ.differentiable (by norm_num)
  have hd : deriv (fun t => 1 - Φ t + 2 * Γ t ^ 2) =
      fun t => -deriv Φ t + 4 * (Γ t * deriv Γ t) := by
    funext t
    have h := ((hΦd t).hasDerivAt.const_sub 1).add
      (((hΓd t).hasDerivAt.pow 2).const_mul 2)
    convert h.deriv using 1
    ring
  rw [hd]
  have h := (hΦ.differentiable_deriv_two x).hasDerivAt.neg.add
    (((hΓd x).hasDerivAt.mul
      (hΓ.differentiable_deriv_two x).hasDerivAt).const_mul 4)
  convert h.deriv using 1
  ring

private theorem velocities_le_from_energy {β : ℝ} {Φ Γ : ℝ → ℝ}
    (hβ₄ : β < 4)
    (hΦrange : ∀ x, 0 < Φ x ∧ Φ x < 1)
    (hΓpos : ∀ x, 0 < Γ x)
    (hH : ∀ x, (deriv Φ x) ^ 2 + (1 / 2 : ℝ) * (deriv Γ x) ^ 2 =
      Γ x ^ 2 * Φ x ^ 2 + (β / 2) * (1 - Φ x ^ 2) ^ 2) (x : ℝ) :
    |deriv Φ x| ≤ Γ x + 3 * (1 - Φ x) ∧
      |deriv Γ x| ≤ 2 * Γ x + 4 * (1 - Φ x) := by
  have hf : 0 ≤ 1 - Φ x := sub_nonneg.mpr (hΦrange x).2.le
  have hΦsq : Φ x ^ 2 ≤ 1 := by
    nlinarith only [(hΦrange x).1, (hΦrange x).2,
      mul_nonneg (hΦrange x).1.le (sub_nonneg.mpr (hΦrange x).2.le)]
  have hplus : (1 + Φ x) ^ 2 ≤ 4 := by
    nlinarith only [(hΦrange x).1, (hΦrange x).2, hΦsq]
  have hpotential : β / 2 * (1 - Φ x ^ 2) ^ 2 ≤ 8 * (1 - Φ x) ^ 2 := by
    calc
      β / 2 * (1 - Φ x ^ 2) ^ 2 =
          β / 2 * ((1 - Φ x) ^ 2 * (1 + Φ x) ^ 2) := by ring
      _ ≤ 2 * ((1 - Φ x) ^ 2 * (1 + Φ x) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hβ₄])
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ 2 * ((1 - Φ x) ^ 2 * 4) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hplus (sq_nonneg _)) (by norm_num)
      _ = 8 * (1 - Φ x) ^ 2 := by ring
  have hΓpotential : Γ x ^ 2 * Φ x ^ 2 ≤ Γ x ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg (Γ x)) (sub_nonneg.mpr hΦsq)]
  have henergy : (deriv Φ x) ^ 2 + (deriv Γ x) ^ 2 / 2 ≤
      Γ x ^ 2 + 8 * (1 - Φ x) ^ 2 := by
    linarith only [hH x, hΓpotential, hpotential]
  have hscalar : (deriv Φ x) ^ 2 ≤ (Γ x + 3 * (1 - Φ x)) ^ 2 := by
    nlinarith only [henergy, sq_nonneg (deriv Γ x), sq_nonneg (1 - Φ x),
      mul_nonneg (hΓpos x).le hf]
  have hgauge : (deriv Γ x) ^ 2 ≤ (2 * Γ x + 4 * (1 - Φ x)) ^ 2 := by
    nlinarith only [henergy, sq_nonneg (deriv Φ x), sq_nonneg (Γ x),
      mul_nonneg (hΓpos x).le hf]
  exact ⟨abs_le_of_sq_le_sq hscalar
      (add_nonneg (hΓpos x).le (mul_nonneg (by norm_num) hf)),
    abs_le_of_sq_le_sq hgauge
      (add_nonneg (mul_nonneg (by norm_num) (hΓpos x).le)
        (mul_nonneg (by norm_num) hf))⟩

private theorem centered_right_tail_bound {β b : ℝ} {Φ Γ : ℝ → ℝ}
    (hβ₀ : 0 < β) (hβ₄ : β < 4) (hb : 0 < b) (hbβ : b ≤ β)
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hΦode : ∀ x, deriv (deriv Φ) x =
      Γ x ^ 2 * Φ x + β * Φ x * (Φ x ^ 2 - 1))
    (hΓode : ∀ x, deriv (deriv Γ) x = 2 * Γ x * Φ x ^ 2)
    (hhalf : Φ 0 = 1 / 2)
    (hs : ∀ x : ℝ,
      0 < Φ x ∧ Φ x < 1 ∧ 0 < deriv Φ x ∧ 0 < Γ x ∧
        -Real.sqrt β < deriv Γ x ∧ deriv Γ x < 0 ∧
          0 < deriv (deriv Γ) x)
    (hH : ∀ x, (deriv Φ x) ^ 2 + (1 / 2 : ℝ) * (deriv Γ x) ^ 2 =
      Γ x ^ 2 * Φ x ^ 2 + (β / 2) * (1 - Φ x ^ 2) ^ 2) :
    ∀ x ≥ 0, |1 - Φ x| + |Γ x| + |deriv Φ x| + |deriv Γ x| ≤
      200000 * Real.exp (-Real.sqrt (b / 8) * x) := by
  have hβB : β ≤ 4 := hβ₄.le
  have hroot : Real.sqrt β ≤ Real.sqrt (4 : ℝ) := Real.sqrt_le_sqrt hβB
  have hΓlower : ∀ x, -Real.sqrt 4 ≤ deriv Γ x := by
    intro x
    linarith only [hroot, (hs x).2.2.2.2.1]
  have hG₀ : Γ 0 ≤ 80 := by
    have h := InterfaceCauchyBounds.gauge_at_half_height_le β 4 Φ Γ
      hβ₀ hβB hΦ hΓ hΦode hhalf
      (fun x => ⟨(hs x).1, (hs x).2.1⟩)
      (fun x => (hs x).2.2.1.le) (fun x => (hs x).2.2.2.1) hΓlower
    norm_num at h
    exact h
  have hΦmono : Monotone Φ :=
    monotone_of_deriv_nonneg (hΦ.differentiable (by norm_num))
      (fun x => (hs x).2.2.1.le)
  have hΓanti : Antitone Γ :=
    antitone_of_deriv_nonpos (hΓ.differentiable (by norm_num))
      (fun x => (hs x).2.2.2.2.2.1.le)
  have hΦhalf : ∀ x ≥ 0, 1 / 2 ≤ Φ x := by
    intro x hx
    rw [← hhalf]
    exact hΦmono hx
  have hΓbounds : ∀ x ≥ 0, 0 ≤ Γ x ∧ Γ x ≤ 80 := by
    intro x hx
    exact ⟨(hs x).2.2.2.1.le, (hΓanti hx).trans hG₀⟩
  have hΓcurve : ∀ x ≥ 0, (Real.sqrt (1 / 2 : ℝ)) ^ 2 * Γ x ≤
      deriv (deriv Γ) x := by
    intro x hx
    rw [Real.sq_sqrt (by norm_num), hΓode]
    have hΦsq : (1 / 4 : ℝ) ≤ Φ x ^ 2 := by
      nlinarith only [sq_nonneg (Φ x - 1 / 2), hΦhalf x hx]
    have hp := mul_nonneg (hΓbounds x hx).1 (sub_nonneg.mpr hΦsq)
    nlinarith only [hp]
  have hΓexp := CHMOBarrier.le_exp_of_bounded_nonneg_curvature
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)) hΓ hΓbounds hΓcurve
  let q : ℝ := Real.sqrt (b / 8)
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith only [hb])
  have hqsq : q ^ 2 = b / 8 := Real.sq_sqrt (by linarith only [hb])
  have hqle : q ≤ Real.sqrt (1 / 2 : ℝ) :=
    Real.sqrt_le_sqrt (by linarith only [hbβ, hβ₄])
  have hΓdecay : ∀ x ≥ 0, Γ x ≤ 80 * Real.exp (-q * x) := by
    intro x hx
    have he := Real.exp_le_exp.mpr
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hqle) hx] :
        -Real.sqrt (1 / 2 : ℝ) * x ≤ -q * x)
    calc
      Γ x ≤ Γ 0 * Real.exp (-Real.sqrt (1 / 2 : ℝ) * x) := by
        simpa only [sub_zero] using hΓexp x hx
      _ ≤ 80 * Real.exp (-Real.sqrt (1 / 2 : ℝ) * x) :=
        mul_le_mul_of_nonneg_right hG₀ (Real.exp_pos _).le
      _ ≤ 80 * Real.exp (-q * x) :=
        mul_le_mul_of_nonneg_left he (by norm_num)
  let h : ℝ → ℝ := fun x => 1 - Φ x + 2 * Γ x ^ 2
  have hh : ContDiff ℝ 2 h :=
    (contDiff_const.sub hΦ).add (contDiff_const.mul (hΓ.pow 2))
  have hhbound : ∀ x ≥ 0, 0 ≤ h x ∧ h x ≤ 12801 := by
    intro x hx
    have hΓsq : Γ x ^ 2 ≤ 6400 := by
      nlinarith only [(hΓbounds x hx).1, (hΓbounds x hx).2,
        mul_nonneg (hΓbounds x hx).1 (sub_nonneg.mpr (hΓbounds x hx).2)]
    dsimp only [h]
    constructor
    · nlinarith only [(hs x).2.1, sq_nonneg (Γ x)]
    · nlinarith only [(hs x).1, hΓsq]
  have hhcurve : ∀ x ≥ 0, q ^ 2 * h x ≤ deriv (deriv h) x := by
    intro x hx
    have hφ := hΦhalf x hx
    have hf : 0 ≤ 1 - Φ x := sub_nonneg.mpr (hs x).2.1.le
    have hcoef₁ : b / 8 ≤ β * Φ x * (1 + Φ x) := by
      have hp : (3 / 4 : ℝ) ≤ Φ x * (1 + Φ x) := by
        nlinarith only [hφ, sq_nonneg (Φ x - 1 / 2)]
      have hpβ := mul_le_mul_of_nonneg_left hp hβ₀.le
      nlinarith only [hpβ, hbβ, hb]
    have hcoef₂ : b / 4 ≤ 8 * Φ x ^ 2 - Φ x := by
      nlinarith only [hφ, (hs x).2.1, sq_nonneg (Φ x - 1 / 2), hbβ, hβ₄]
    have hp₁ := mul_nonneg (sub_nonneg.mpr hcoef₁) hf
    have hp₂ := mul_nonneg (sub_nonneg.mpr hcoef₂) (sq_nonneg (Γ x))
    change q ^ 2 * (1 - Φ x + 2 * Γ x ^ 2) ≤
      deriv (deriv (fun t => 1 - Φ t + 2 * Γ t ^ 2)) x
    rw [second_deriv_one_sub_add_two_sq hΦ hΓ, hΦode, hΓode, hqsq]
    nlinarith only [hp₁, hp₂, sq_nonneg (deriv Γ x)]
  have hhdecay := CHMOBarrier.le_exp_of_bounded_nonneg_curvature hq hh hhbound hhcurve
  have hfdecay : ∀ x ≥ 0, 1 - Φ x ≤ 12801 * Real.exp (-q * x) := by
    intro x hx
    calc
      1 - Φ x ≤ h x := by dsimp only [h]; nlinarith only [sq_nonneg (Γ x)]
      _ ≤ h 0 * Real.exp (-q * x) := by
        simpa only [sub_zero] using hhdecay x hx
      _ ≤ 12801 * Real.exp (-q * x) :=
        mul_le_mul_of_nonneg_right (hhbound 0 le_rfl).2 (Real.exp_pos _).le
  intro x hx
  have hv := velocities_le_from_energy hβ₄
    (fun t => ⟨(hs t).1, (hs t).2.1⟩) (fun t => (hs t).2.2.2.1) hH x
  rw [abs_of_nonneg (sub_nonneg.mpr (hs x).2.1.le),
    abs_of_pos (hs x).2.2.2.1]
  change 1 - Φ x + Γ x + |deriv Φ x| + |deriv Γ x| ≤
    200000 * Real.exp (-q * x)
  nlinarith only [hv.1, hv.2, hΓdecay x hx, hfdecay x hx, (Real.exp_pos (-q * x)).le]

theorem right_tail_bound_of_halfheight {β : Ioo (0 : ℝ) 4} {b : ℝ}
    (hb : 0 < b) (hbβ : b ≤ (β : ℝ))
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U)
    {s : ℝ} (hs : U.1 s = 1 / 2) :
    ∀ x, s ≤ x →
      |1 - U.1 x| + |U.2 x| + |deriv U.1 x| + |deriv U.2 x| ≤
        200000 * Real.exp (-Real.sqrt (b / 8) * (x - s)) := by
  obtain ⟨V, _, huniq, hsigns, henergy⟩ :=
    interface_exists_unique (β : ℝ) β.property.1 β.property.2
  have hUV : U = V := huniq U hU
  rw [← hUV] at hsigns henergy
  let Φ : ℝ → ℝ := CHMO.translateProfile s U.1
  let Γ : ℝ → ℝ := CHMO.translateProfile s U.2
  have hΦ : ContDiff ℝ 2 Φ := CHMO.contDiff_translateProfile s hU.1
  have hΓ : ContDiff ℝ 2 Γ := CHMO.contDiff_translateProfile s hU.2.1
  have hΦd (t : ℝ) : deriv Φ t = deriv U.1 (t + s) :=
    CHMO.deriv_translateProfile s (hU.1.differentiable (by norm_num)) t
  have hΓd (t : ℝ) : deriv Γ t = deriv U.2 (t + s) :=
    CHMO.deriv_translateProfile s (hU.2.1.differentiable (by norm_num)) t
  have hΦdd (t : ℝ) : deriv (deriv Φ) t = deriv (deriv U.1) (t + s) :=
    CHMO.second_deriv_translateProfile s hU.1 t
  have hΓdd (t : ℝ) : deriv (deriv Γ) t = deriv (deriv U.2) (t + s) :=
    CHMO.second_deriv_translateProfile s hU.2.1 t
  have hΦode : ∀ t, deriv (deriv Φ) t =
      Γ t ^ 2 * Φ t + (β : ℝ) * Φ t * (Φ t ^ 2 - 1) := by
    intro t
    simpa only [hΦdd, Φ, Γ, CHMO.translateProfile] using hU.2.2.1 (t + s)
  have hΓode : ∀ t, deriv (deriv Γ) t = 2 * Γ t * Φ t ^ 2 := by
    intro t
    simpa only [hΓdd, Φ, Γ, CHMO.translateProfile] using hU.2.2.2.1 (t + s)
  have hhalf : Φ 0 = 1 / 2 := by simpa only [Φ, CHMO.translateProfile, zero_add] using hs
  have hcenterSigns : ∀ t : ℝ,
      0 < Φ t ∧ Φ t < 1 ∧ 0 < deriv Φ t ∧ 0 < Γ t ∧
        -Real.sqrt (β : ℝ) < deriv Γ t ∧ deriv Γ t < 0 ∧
          0 < deriv (deriv Γ) t := by
    intro t
    simpa only [hΦd, hΓd, hΓdd, Φ, Γ, CHMO.translateProfile] using hsigns (t + s)
  have hcenterEnergy : ∀ t,
      (deriv Φ t) ^ 2 + (1 / 2 : ℝ) * (deriv Γ t) ^ 2 =
        Γ t ^ 2 * Φ t ^ 2 + ((β : ℝ) / 2) * (1 - Φ t ^ 2) ^ 2 := by
    intro t
    simpa only [hΦd, hΓd, Φ, Γ, CHMO.translateProfile] using henergy (t + s)
  have hbound := centered_right_tail_bound β.property.1 β.property.2 hb hbβ
    hΦ hΓ hΦode hΓode hhalf hcenterSigns hcenterEnergy
  intro x hx
  have h := hbound (x - s) (sub_nonneg.mpr hx)
  simpa only [hΦd, hΓd, Φ, Γ, CHMO.translateProfile, sub_add_cancel] using h

end GiantVortex.InterfaceRightTailBounds

end
