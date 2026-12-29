module

public import GiantVortex.WeberActualModelKernel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Gaussian-damped magnetic position Green row on one fixed positive
ray. Positivity of the actual denominator is part of the constructor carrier.
This is a literal auxiliary row, with no selected physical solution. -/

public section

open Real Set
open scoped Topology

namespace GiantVortex.DampedMagneticGreen

open WeberActualModelKernel

@[expose] noncomputable def dampedMagneticRow {X : ℝ} (_hX : 1 ≤ X)
    (h0 p : C(Iic (-X), ℝ)) (_hp : ∀ z, 0 < p z)
    (d : ℝ) (r : Ici X) (t : ℝ) : ℝ :=
  max (X + t - (r : ℝ)) 0 * clamp h0 (-(X + t)) *
    exp (-d * (X + t) ^ 2) / clamp p (-(r : ℝ))

theorem dampedMagneticRow_zero_of_le {X : ℝ} (hX : 1 ≤ X)
    (h0 p : C(Iic (-X), ℝ)) (hp : ∀ z, 0 < p z)
    (d : ℝ) (r : Ici X) {t : ℝ} (ht : t ≤ (r : ℝ) - X) :
    dampedMagneticRow hX h0 p hp d r t = 0 := by
  have hz : X + t - (r : ℝ) ≤ 0 := by linarith only [ht]
  rw [dampedMagneticRow, max_eq_right hz, zero_mul, zero_mul, zero_div]

private theorem clamp_family_continuous {A : Type*} [TopologicalSpace A] {c : ℝ}
    (F : A → C(Iic c, ℝ))
    (hF : Continuous (fun z : A × Iic c => F z.1 z.2)) :
    Continuous (fun z : A × ℝ => clamp (F z.1) z.2) :=
  hF.comp (continuous_fst.prodMk
    ((continuous_snd.min continuous_const).subtype_mk (fun z => min_le_right z.2 c)))

theorem dampedMagneticRow_joint_continuous {A : Type*} [TopologicalSpace A]
    {X : ℝ} (hX : 1 ≤ X) (h0 p : A → C(Iic (-X), ℝ))
    (hp : ∀ a z, 0 < p a z)
    (hh0 : Continuous (fun z : A × Iic (-X) => h0 z.1 z.2))
    (hpcont : Continuous (fun z : A × Iic (-X) => p z.1 z.2)) (d : ℝ) :
    Continuous (fun z : A × (Ici X × Ici (0 : ℝ)) =>
      dampedMagneticRow hX (h0 z.1) (p z.1) (hp z.1) d z.2.1 (z.2.2 : ℝ)) := by
  have hs : Continuous (fun z : A × (Ici X × Ici (0 : ℝ)) =>
      X + (z.2.2 : ℝ)) :=
    continuous_const.add (continuous_subtype_val.comp continuous_snd.snd)
  have hr : Continuous (fun z : A × (Ici X × Ici (0 : ℝ)) => (z.2.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd.fst
  have hH := (clamp_family_continuous h0 hh0).comp (continuous_fst.prodMk hs.neg)
  have hP := (clamp_family_continuous p hpcont).comp (continuous_fst.prodMk hr.neg)
  have hgauss : Continuous (fun z : A × (Ici X × Ici (0 : ℝ)) =>
      exp (-d * (X + (z.2.2 : ℝ)) ^ 2)) :=
    (continuous_const.mul (hs.pow 2)).rexp
  have hnum := (((hs.sub hr).max (continuous_const (y := (0 : ℝ)))).mul hH).mul hgauss
  exact hnum.div hP
    (fun z => (clamp_pos (p z.1) (hp z.1) (-(z.2.1 : ℝ))).ne')

/-- The actual comparison powers and model Gaussian yield a cubic Gaussian
majorant, uniformly over every output point of the common ray. -/
theorem dampedMagneticRow_nonneg_and_abs_le {X k L U : ℝ}
    (hX : 1 ≤ X) (hkpos : 0 < k) (hkupper : k ≤ 2)
    (hL : 0 < L) (hU : 0 ≤ U)
    (h0 p : C(Iic (-X), ℝ)) (hp : ∀ z, 0 < p z)
    (hh0 : ∀ z, 0 ≤ h0 z)
    (hupper : ∀ s : Ici X, clamp h0 (-(s : ℝ)) ≤
      U * (s : ℝ) ^ k * exp (-k * (s : ℝ) ^ 2))
    (hlower : ∀ r : Ici X, L * (r : ℝ) ^ (k - 2) *
      exp (-k * (r : ℝ) ^ 2) ≤ clamp p (-(r : ℝ)))
    (d : ℝ) (r : Ici X) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ dampedMagneticRow hX h0 p hp d r t ∧
      |dampedMagneticRow hX h0 p hp d r t| ≤
        (U / L) * (X + t) ^ 3 * exp (-d * (X + t) ^ 2) := by
  let s : ℝ := X + t
  have hsX : X ≤ s := le_add_of_nonneg_right ht
  have hrpos : 0 < (r : ℝ) := zero_lt_one.trans_le (hX.trans r.property)
  have hspos : 0 < s := zero_lt_one.trans_le (hX.trans hsX)
  have hH : 0 ≤ clamp h0 (-s) := hh0 _
  have hP : 0 < clamp p (-(r : ℝ)) := clamp_pos p hp _
  have hrow : 0 ≤ dampedMagneticRow hX h0 p hp d r t := by
    exact div_nonneg (mul_nonneg
      (mul_nonneg (le_max_right _ _) hH) (exp_pos _).le) hP.le
  refine ⟨hrow, ?_⟩
  rw [abs_of_nonneg hrow]
  by_cases hrs : (r : ℝ) ≤ s
  · have hpower : s ^ (k - 2) ≤ (r : ℝ) ^ (k - 2) :=
      rpow_le_rpow_of_nonpos hrpos hrs (sub_nonpos.mpr hkupper)
    have hsquare : (r : ℝ) ^ 2 ≤ s ^ 2 :=
      (sq_le_sq₀ hrpos.le hspos.le).2 hrs
    have hexp : exp (-k * s ^ 2) ≤ exp (-k * (r : ℝ) ^ 2) :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsquare (neg_nonpos.mpr hkpos.le))
    have hden : L * s ^ (k - 2) * exp (-k * s ^ 2) ≤
        clamp p (-(r : ℝ)) := by
      apply le_trans ?_ (hlower r)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpower hL.le) hexp
        (exp_pos _).le (mul_nonneg hL.le (rpow_nonneg hrpos.le _))
    have hdenpos : 0 < L * s ^ (k - 2) * exp (-k * s ^ 2) :=
      mul_pos (mul_pos hL (rpow_pos_of_pos hspos _)) (exp_pos _)
    have hlen : s - (r : ℝ) ≤ s := sub_le_self _ hrpos.le
    have hnum : max (s - (r : ℝ)) 0 * clamp h0 (-s) * exp (-d * s ^ 2) ≤
        (s * (U * s ^ k * exp (-k * s ^ 2))) * exp (-d * s ^ 2) := by
      rw [max_eq_left (sub_nonneg.mpr hrs)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hlen (hupper ⟨s, hsX⟩) hH hspos.le) (exp_pos _).le
    have hnum0 : 0 ≤ (s * (U * s ^ k * exp (-k * s ^ 2))) * exp (-d * s ^ 2) :=
      mul_nonneg (mul_nonneg hspos.le
        (mul_nonneg (mul_nonneg hU (rpow_nonneg hspos.le _)) (exp_pos _).le))
        (exp_pos _).le
    have hpow : s ^ k = s ^ 2 * s ^ (k - 2) := by
      calc
        s ^ k = s ^ ((2 : ℝ) + (k - 2)) := by congr 1; ring
        _ = s ^ (2 : ℝ) * s ^ (k - 2) := rpow_add hspos _ _
        _ = _ := by rw [rpow_two]
    change max (s - (r : ℝ)) 0 * clamp h0 (-s) * exp (-d * s ^ 2) /
        clamp p (-(r : ℝ)) ≤ (U / L) * s ^ 3 * exp (-d * s ^ 2)
    calc
      _ ≤ ((s * (U * s ^ k * exp (-k * s ^ 2))) * exp (-d * s ^ 2)) /
          (L * s ^ (k - 2) * exp (-k * s ^ 2)) :=
        div_le_div₀ hnum0 hnum hdenpos hden
      _ = _ := by
        rw [hpow]
        field_simp [hL.ne', (rpow_pos_of_pos hspos (k - 2)).ne', (exp_pos (-k * s ^ 2)).ne']
  · have hzero : s - (r : ℝ) ≤ 0 := sub_nonpos.mpr (le_of_not_ge hrs)
    change max (s - (r : ℝ)) 0 * clamp h0 (-s) * exp (-d * s ^ 2) /
        clamp p (-(r : ℝ)) ≤ (U / L) * s ^ 3 * exp (-d * s ^ 2)
    rw [max_eq_right hzero, zero_mul, zero_mul, zero_div]
    exact mul_nonneg (mul_nonneg (div_nonneg hU hL.le) (pow_nonneg hspos.le 3))
      (exp_pos _).le

end GiantVortex.DampedMagneticGreen

end
