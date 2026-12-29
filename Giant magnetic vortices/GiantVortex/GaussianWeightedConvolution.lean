module

public import GiantVortex.GaussianIntervalMoments
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Generic scalar Gaussian weighted convolution estimates on finite intervals. -/

public section
open Set MeasureTheory
namespace GiantVortex.GaussianInterval

/-- The weighted envelope to the left of the observation point. -/
theorem weighted_gaussian_left_envelope {C M c p K s x : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hp : 0 ≤ p) (hs : 1 ≤ s) (hsx : s ≤ x) :
    (C / (1 + min x s) * Real.exp (-2 * c * |x ^ 2 - s ^ 2|)) *
      (M * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2))) ≤
      (C * M * (1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2))) *
        Real.exp (-c * (x ^ 2 - s ^ 2)) := by
  have hbs : 0 < 1 + s := by linarith only [hs]
  have hsq : s ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hs) hsx 2
  have he : Real.exp (-2 * c * (x ^ 2 - s ^ 2)) * Real.exp (-c * (s ^ 2 - K ^ 2)) =
      Real.exp (-c * (x ^ 2 - K ^ 2)) * Real.exp (-c * (x ^ 2 - s ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hid : (C / (1 + s) * Real.exp (-2 * c * (x ^ 2 - s ^ 2))) *
      (M * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2))) =
      (C * M * (1 + s) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2))) *
        Real.exp (-c * (x ^ 2 - s ^ 2)) := by
    rw [Real.rpow_add_one hbs.ne']
    calc
      _ = C * M * (1 + s) ^ p *
          (Real.exp (-2 * c * (x ^ 2 - s ^ 2)) * Real.exp (-c * (s ^ 2 - K ^ 2))) := by
        field_simp [hbs.ne']
      _ = _ := by rw [he]; ring
  have hpow := Real.rpow_le_rpow hbs.le (by linarith only [hsx] : 1 + s ≤ 1 + x) hp
  have hcoef : 0 ≤ C * M * Real.exp (-c * (x ^ 2 - K ^ 2)) * Real.exp (-c * (x ^ 2 - s ^ 2)) := by
    positivity
  have hm := mul_le_mul_of_nonneg_left hpow hcoef
  rw [min_eq_right hsx, abs_of_nonneg (sub_nonneg.mpr hsq), hid]
  convert hm using 1 <;> ring

/-- The weighted envelope to the right, with excess Gaussian decay discarded. -/
theorem weighted_gaussian_right_envelope {C M c p K s x : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hc : 0 ≤ c) (hx : 1 ≤ x) (hxs : x ≤ s) :
    (C / (1 + min x s) * Real.exp (-2 * c * |x ^ 2 - s ^ 2|)) *
      (M * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2))) ≤
      (C * M / (1 + x) * Real.exp (-c * (x ^ 2 - K ^ 2))) *
        ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - x ^ 2))) := by
  have hbx : 0 < 1 + x := by linarith only [hx]
  have hbs : 0 < 1 + s := by linarith only [hx, hxs]
  have hsq : x ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hx) hxs 2
  have he : Real.exp (-2 * c * (s ^ 2 - x ^ 2)) * Real.exp (-c * (s ^ 2 - K ^ 2)) =
      Real.exp (-c * (x ^ 2 - K ^ 2)) * Real.exp (-(3 * c) * (s ^ 2 - x ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hid : (C / (1 + x) * Real.exp (-2 * c * (s ^ 2 - x ^ 2))) *
      (M * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2))) =
      (C * M / (1 + x) * Real.exp (-c * (x ^ 2 - K ^ 2))) *
        (1 + s) ^ (p + 1) * Real.exp (-(3 * c) * (s ^ 2 - x ^ 2)) := by
    calc
      _ = C * M / (1 + x) * (1 + s) ^ (p + 1) *
          (Real.exp (-2 * c * (s ^ 2 - x ^ 2)) * Real.exp (-c * (s ^ 2 - K ^ 2))) := by ring
      _ = _ := by rw [he]; ring
  have hdecay : Real.exp (-(3 * c) * (s ^ 2 - x ^ 2)) ≤ Real.exp (-c * (s ^ 2 - x ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_nonneg hc (sub_nonneg.mpr hsq)
    nlinarith only [hh]
  have hcoef : 0 ≤ (C * M / (1 + x) * Real.exp (-c * (x ^ 2 - K ^ 2))) * (1 + s) ^ (p + 1) := by
    positivity
  have hm := mul_le_mul_of_nonneg_left hdecay hcoef
  rw [min_eq_left hxs, abs_sub_comm (x ^ 2) (s ^ 2), abs_of_nonneg (sub_nonneg.mpr hsq), hid]
  convert hm using 1
  ring

/-- A scalar Gaussian kernel envelope acts boundedly on the weighted forcing class.
The integrable-input form also applies to kernels with an integrable diagonal jump. -/
theorem gaussian_weighted_convolution_bound {G F : ℝ → ℝ} {C M c p K T x : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hc : 0 < c) (hp : 0 ≤ p)
    (hK : 1 ≤ K) (hpcut : p ≤ c * K ^ 2) (hx : x ∈ Icc K T)
    (hInt : IntervalIntegrable (fun s => G s * F s) volume K T)
    (hG : ∀ s ∈ Icc K T,
      |G s| ≤ C / (1 + min x s) * Real.exp (-2 * c * |x ^ 2 - s ^ 2|))
    (hF : ∀ s ∈ Icc K T,
      |F s| ≤ M * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2))) :
    |∫ s in K..T, G s * F s| ≤
      (4 * C * M / c) / (1 + x) * (1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2)) := by
  have hKT : K ≤ T := hx.1.trans hx.2
  have hx1 : 1 ≤ x := hK.trans hx.1
  have hbx : 0 < 1 + x := by linarith only [hx1]
  have hsubL : Icc K x ⊆ Icc K T := fun s hs => ⟨hs.1, hs.2.trans hx.2⟩
  have hsubR : Icc x T ⊆ Icc K T := fun s hs => ⟨hx.1.trans hs.1, hs.2⟩
  have hIL : IntervalIntegrable (fun s => G s * F s) volume K x :=
    hInt.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hKT]; exact hsubL)
  have hIR : IntervalIntegrable (fun s => G s * F s) volume x T :=
    hInt.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hKT]; exact hsubR)
  have hprod : ∀ s ∈ Icc K T, |G s * F s| ≤
      (C / (1 + min x s) * Real.exp (-2 * c * |x ^ 2 - s ^ 2|)) *
        (M * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2))) := by
    intro s hs
    rw [abs_mul]
    exact mul_le_mul (hG s hs) (hF s hs) (abs_nonneg _) ((abs_nonneg _).trans (hG s hs))
  let L : ℝ := C * M * (1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2))
  let R : ℝ := C * M / (1 + x) * Real.exp (-c * (x ^ 2 - K ^ 2))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hleftPoint : ∀ s ∈ Icc K x,
      |G s * F s| ≤ L * Real.exp (-c * (x ^ 2 - s ^ 2)) := by
    intro s hs
    exact (hprod s (hsubL hs)).trans
      (weighted_gaussian_left_envelope hC hM hp (hK.trans hs.1) hs.2)
  have hrightPoint : ∀ s ∈ Icc x T,
      |G s * F s| ≤ R * ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - x ^ 2))) := by
    intro s hs
    exact (hprod s (hsubR hs)).trans
      (weighted_gaussian_right_envelope hC hM hc.le hx1 hs.1)
  have hleftIntegral := intervalIntegral.integral_mono_on (μ := volume) hx.1 hIL.abs
    ((show Continuous (fun s : ℝ => L * Real.exp (-c * (x ^ 2 - s ^ 2))) by fun_prop).intervalIntegrable K x)
    hleftPoint
  rw [intervalIntegral.integral_const_mul] at hleftIntegral
  have hleftMoment := mul_le_mul_of_nonneg_left (backward_gaussian_moment hc hK hx.1) hL
  have hleftAbs : |∫ s in K..x, G s * F s| ≤ L * (2 / (c * (1 + x))) :=
    (intervalIntegral.abs_integral_le_integral_abs hx.1).trans (hleftIntegral.trans hleftMoment)
  have hbR : ∀ s ∈ Icc x T, 0 < 1 + s := by
    intro s hs
    linarith only [hbx, hs.1]
  have hpowR : ContinuousOn (fun s : ℝ => (1 + s) ^ (p + 1)) (Icc x T) :=
    (continuousOn_const.add continuousOn_id).rpow_const (fun s hs => Or.inl (hbR s hs).ne')
  have hupperR : ContinuousOn
      (fun s : ℝ => R * ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - x ^ 2)))) (Icc x T) :=
    continuousOn_const.mul (hpowR.mul
      (show Continuous (fun s : ℝ => Real.exp (-c * (s ^ 2 - x ^ 2))) by fun_prop).continuousOn)
  have hrightIntegral := intervalIntegral.integral_mono_on (μ := volume) hx.2 hIR.abs
    (hupperR.intervalIntegrable_of_Icc hx.2) hrightPoint
  simp only [intervalIntegral.integral_const_mul] at hrightIntegral
  have hrightMoment := mul_le_mul_of_nonneg_left
    (polynomial_gaussian_tail_moment hc hK hpcut hx.1 hx.2) hR
  have hrightAbs : |∫ s in x..T, G s * F s| ≤ R * ((2 / c) * (1 + x) ^ p) :=
    (intervalIntegral.abs_integral_le_integral_abs hx.2).trans (hrightIntegral.trans hrightMoment)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hIL hIR
  have hsum := (abs_add_le (∫ s in K..x, G s * F s) (∫ s in x..T, G s * F s)).trans
    (add_le_add hleftAbs hrightAbs)
  have hconst : L * (2 / (c * (1 + x))) + R * ((2 / c) * (1 + x) ^ p) =
      (4 * C * M / c) / (1 + x) * (1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2)) := by
    dsimp only [L, R]
    field_simp [hc.ne', hbx.ne']
    ring
  rw [← hsplit]
  exact hsum.trans_eq hconst

/-- Continuity supplies the integrability required for the weighted convolution estimate. -/
theorem gaussian_weighted_convolution_bound_of_continuousOn
    {G F : ℝ → ℝ} {C M c p K T x : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hc : 0 < c) (hp : 0 ≤ p)
    (hK : 1 ≤ K) (hpcut : p ≤ c * K ^ 2) (hx : x ∈ Icc K T)
    (hGc : ContinuousOn G (Icc K T)) (hFc : ContinuousOn F (Icc K T))
    (hG : ∀ s ∈ Icc K T,
      |G s| ≤ C / (1 + min x s) * Real.exp (-2 * c * |x ^ 2 - s ^ 2|))
    (hF : ∀ s ∈ Icc K T,
      |F s| ≤ M * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2))) :
    |∫ s in K..T, G s * F s| ≤
      (4 * C * M / c) / (1 + x) * (1 + x) ^ p * Real.exp (-c * (x ^ 2 - K ^ 2)) := by
  have hInt : IntervalIntegrable (fun s => G s * F s) volume K T :=
    (hGc.mul hFc).intervalIntegrable_of_Icc (hx.1.trans hx.2)
  exact gaussian_weighted_convolution_bound hC hM hc hp hK hpcut hx hInt hG hF

end GiantVortex.GaussianInterval
end
