module

public import GiantVortex.GaussianPolynomialMonotonicity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite Gaussian moments with real polynomial exponents. -/

public section
open Set MeasureTheory
namespace GiantVortex.GaussianInterval

/-- A real-power Gaussian tail moment, with the cutoff depending on the exponent. -/
theorem polynomial_gaussian_tail_moment {c p K η T : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hp : p ≤ c * K ^ 2)
    (hKη : K ≤ η) (hηT : η ≤ T) :
    (∫ s in η..T, (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - η ^ 2))) ≤
      (2 / c) * (1 + η) ^ p := by
  have hη : 1 ≤ η := hK.trans hKη
  have hb : ∀ x ∈ Icc η T, 0 < 1 + x := by
    intro x hx
    linarith only [hη, hx.1]
  let H : ℝ → ℝ := fun t => -(2 / c) * ((1 + t) ^ p * Real.exp (-c * (t ^ 2 - η ^ 2)))
  let D : ℝ → ℝ := fun t => -(2 / c) *
    ((p / (1 + t) - 2 * c * t) * (1 + t) ^ p * Real.exp (-c * (t ^ 2 - η ^ 2)))
  have hd : ∀ x ∈ Icc η T, HasDerivAt H (D x) x :=
    fun x hx => (shifted_weight_hasDerivAt (c := c) (q := p) (a := η) (hb x hx)).const_mul (-(2 / c))
  have hpow : ContinuousOn (fun x : ℝ => (1 + x) ^ p) (Icc η T) :=
    (continuousOn_const.add continuousOn_id).rpow_const (fun x hx => Or.inl (hb x hx).ne')
  have hdiv : ContinuousOn (fun x : ℝ => p / (1 + x)) (Icc η T) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun x hx => (hb x hx).ne')
  have hD : ContinuousOn D (Icc η T) :=
    continuousOn_const.mul ((hdiv.sub ((continuousOn_const.mul continuousOn_const).mul continuousOn_id)).mul hpow |>.mul
      (show Continuous (fun x : ℝ => Real.exp (-c * (x ^ 2 - η ^ 2))) by fun_prop).continuousOn)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hηT
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩) (hD.intervalIntegrable_of_Icc hηT)
  have hF : ContinuousOn (fun x : ℝ => (1 + x) ^ (p + 1) * Real.exp (-c * (x ^ 2 - η ^ 2))) (Icc η T) :=
    ((continuousOn_const.add continuousOn_id).rpow_const (fun x hx => Or.inl (hb x hx).ne')).mul
      (show Continuous (fun x : ℝ => Real.exp (-c * (x ^ 2 - η ^ 2))) by fun_prop).continuousOn
  have hmain : ∀ x ∈ Icc η T,
      (1 + x) ^ (p + 1) * Real.exp (-c * (x ^ 2 - η ^ 2)) ≤ D x := by
    intro x hx
    have hxK : K ≤ x := hKη.trans hx.1
    have hx1 : 1 ≤ x := hη.trans hx.1
    have hx0 : 0 ≤ x := zero_le_one.trans hx1
    have hsq : K ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hK) hxK 2
    have hmul := mul_le_mul_of_nonneg_left hsq hc.le
    have hcx : 0 ≤ c * x := mul_nonneg hc.le hx0
    have hpx : p ≤ c * x * (1 + x) := by nlinarith only [hp, hmul, hcx]
    have hdivp : p / (1 + x) ≤ c * x := (div_le_iff₀ (hb x hx)).2 hpx
    have hscale := mul_le_mul_of_nonneg_left hdivp (show 0 ≤ 2 / c by positivity)
    have hcancel : 2 / c * (c * x) = 2 * x := by field_simp
    have hid : -(2 / c) * (p / (1 + x) - 2 * c * x) =
        4 * x - (2 / c) * (p / (1 + x)) := by
      field_simp
      ring
    rw [hcancel] at hscale
    have hcoeff : 1 + x ≤ -(2 / c) * (p / (1 + x) - 2 * c * x) := by
      rw [hid]
      linarith only [hscale, hx1]
    have hweight := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (hb x hx).le p))
      (Real.exp_pos (-c * (x ^ 2 - η ^ 2))).le
    dsimp only [D]
    rw [Real.rpow_add_one (hb x hx).ne']
    convert hweight using 1 <;> ring
  have hint := intervalIntegral.integral_mono_on (μ := volume) hηT
    (hF.intervalIntegrable_of_Icc hηT) (hD.intervalIntegrable_of_Icc hηT) hmain
  have hHT : H T ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (mul_nonneg (Real.rpow_nonneg (hb T ⟨hηT, le_rfl⟩).le p) (Real.exp_pos _).le)
  have hHη : H η = -(2 / c) * (1 + η) ^ p := by
    simp only [H, sub_self, mul_zero, Real.exp_zero, mul_one]
  rw [hFTC, hHη] at hint
  linarith only [hint, hHT]

/-- A backward Gaussian interval has mass bounded by its endpoint scale. -/
theorem backward_gaussian_moment {c K η : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hKη : K ≤ η) :
    (∫ s in K..η, Real.exp (-c * (η ^ 2 - s ^ 2))) ≤ 2 / (c * (1 + η)) := by
  have hη : 1 ≤ η := hK.trans hKη
  have hη0 : 0 < η := lt_of_lt_of_le zero_lt_one hη
  let H : ℝ → ℝ := fun t => Real.exp (-c * η * (η - t)) / (c * η)
  have hd : ∀ s : ℝ, HasDerivAt H (Real.exp (-c * η * (η - s))) s := by
    intro s
    have hh := (((hasDerivAt_id s).const_sub η).const_mul (-c * η)).exp.div_const (c * η)
    convert hh using 1 <;> simp only [H, id_eq]
    field_simp [hc.ne', hη0.ne']
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hKη
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => hd s)
    ((show Continuous (fun s : ℝ => Real.exp (-c * η * (η - s))) by fun_prop).intervalIntegrable _ _)
  have hcomp : ∀ s ∈ Icc K η,
      Real.exp (-c * (η ^ 2 - s ^ 2)) ≤ Real.exp (-c * η * (η - s)) := by
    intro s hs
    have hs0 : 0 ≤ s := (zero_le_one.trans hK).trans hs.1
    have hm := mul_nonneg hc.le (mul_nonneg hs0 (sub_nonneg.mpr hs.2))
    exact Real.exp_le_exp.mpr (by nlinarith only [hm])
  have hint := intervalIntegral.integral_mono_on (μ := volume) hKη
    ((show Continuous (fun s : ℝ => Real.exp (-c * (η ^ 2 - s ^ 2))) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun s : ℝ => Real.exp (-c * η * (η - s))) by fun_prop).intervalIntegrable _ _) hcomp
  have hHη : H η = 1 / (c * η) := by
    simp only [H, sub_self, mul_zero, Real.exp_zero]
  have hHK : 0 ≤ H K := div_nonneg (Real.exp_pos _).le (mul_pos hc hη0).le
  have hratio : 1 / (c * η) ≤ 2 / (c * (1 + η)) := by
    apply (div_le_div_iff₀ (mul_pos hc hη0) (mul_pos hc (by linarith only [hη0]))).2
    have hm := mul_nonneg hc.le (sub_nonneg.mpr hη)
    nlinarith only [hm]
  rw [hFTC, hHη] at hint
  exact (hint.trans (sub_le_self _ hHK)).trans hratio

end GiantVortex.GaussianInterval
end
