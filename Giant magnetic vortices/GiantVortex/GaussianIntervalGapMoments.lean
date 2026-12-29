module

public import GiantVortex.GaussianIntervalMoments
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite Gaussian moments with endpoint gaps and real polynomial weights. -/

public section
open Set MeasureTheory
namespace GiantVortex.GaussianInterval

/-- A nonnegative gap power can be absorbed by half of a Gaussian exponent. -/
theorem gap_pow_gaussian_absorb {c b u z : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hu : 0 ≤ u) (hz : b * u ≤ z) (m : ℕ) :
    u ^ m * Real.exp (-c * z) ≤
      ((m.factorial : ℝ) * (2 / (c * b)) ^ m) * Real.exp (-(c / 2) * z) := by
  let t : ℝ := (c / 2) * b * u
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hfac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hp := (div_le_iff₀ hfac).1 (Real.pow_div_factorial_le_exp t ht m)
  have hR : 0 ≤ 2 / (c * b) := by positivity
  have hs := mul_le_mul_of_nonneg_right hp (pow_nonneg hR m)
  have hcancel : t ^ m * (2 / (c * b)) ^ m = u ^ m := by
    rw [← mul_pow]
    congr 1
    dsimp only [t]
    field_simp [hc.ne', hb.ne']
  rw [hcancel] at hs
  have hg := mul_le_mul_of_nonneg_left hz (show 0 ≤ c / 2 by positivity)
  have he : Real.exp t * Real.exp (-c * z) ≤ Real.exp (-(c / 2) * z) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [t]
    nlinarith only [hg]
  have hh := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-c * z)).le
  have hgroup : (Real.exp t * (m.factorial : ℝ) * (2 / (c * b)) ^ m) * Real.exp (-c * z) =
      ((m.factorial : ℝ) * (2 / (c * b)) ^ m) * (Real.exp t * Real.exp (-c * z)) := by ring
  rw [hgroup] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hfac.le (pow_nonneg hR m)))

/-- A finite real-power Gaussian tail with an arbitrary natural gap power. -/
theorem polynomial_gaussian_tail_gap_pow_moment {c p K η T : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hp : p ≤ (c / 2) * K ^ 2)
    (hKη : K ≤ η) (hηT : η ≤ T) (m : ℕ) :
    (∫ s in η..T, (s - η) ^ m * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - η ^ 2))) ≤
      ((m.factorial : ℝ) * (2 / (c * (1 + η))) ^ m) * ((4 / c) * (1 + η) ^ p) := by
  have hη : 1 ≤ η := hK.trans hKη
  have hηb : 0 < 1 + η := by linarith only [hη]
  have hb : ∀ s ∈ Icc η T, 0 < 1 + s := by
    intro s hs
    linarith only [hη, hs.1]
  let C : ℝ := (m.factorial : ℝ) * (2 / (c * (1 + η))) ^ m
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hpow : ContinuousOn (fun s : ℝ => (1 + s) ^ (p + 1)) (Icc η T) :=
    (continuousOn_const.add continuousOn_id).rpow_const (fun s hs => Or.inl (hb s hs).ne')
  have hF : ContinuousOn (fun s : ℝ => (1 + s) ^ (p + 1) * Real.exp (-(c / 2) * (s ^ 2 - η ^ 2))) (Icc η T) :=
    hpow.mul (show Continuous (fun s : ℝ => Real.exp (-(c / 2) * (s ^ 2 - η ^ 2))) by fun_prop).continuousOn
  have hG : ContinuousOn (fun s : ℝ => (s - η) ^ m * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - η ^ 2))) (Icc η T) :=
    (((continuousOn_id.sub continuousOn_const).pow m).mul hpow).mul
      (show Continuous (fun s : ℝ => Real.exp (-c * (s ^ 2 - η ^ 2))) by fun_prop).continuousOn
  have hcmp : ∀ s ∈ Icc η T,
      (s - η) ^ m * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - η ^ 2)) ≤
        C * ((1 + s) ^ (p + 1) * Real.exp (-(c / 2) * (s ^ 2 - η ^ 2))) := by
    intro s hs
    have hgap : (1 + η) * (s - η) ≤ s ^ 2 - η ^ 2 := by
      have hh := mul_nonneg (sub_nonneg.mpr (hη.trans hs.1)) (sub_nonneg.mpr hs.1)
      nlinarith only [hh]
    have hh := gap_pow_gaussian_absorb hc hηb (sub_nonneg.mpr hs.1) hgap m
    have hm := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (hb s hs).le (p + 1))
    dsimp only [C]
    convert hm using 1 <;> ring
  have hint := intervalIntegral.integral_mono_on (μ := volume) hηT
    (hG.intervalIntegrable_of_Icc hηT)
    ((continuousOn_const.mul hF).intervalIntegrable_of_Icc hηT) hcmp
  simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at hint
  have htail := mul_le_mul_of_nonneg_left
    (polynomial_gaussian_tail_moment (by positivity : 0 < c / 2) hK hp hKη hηT) hC
  have hcoef : 2 / (c / 2) = 4 / c := by
    field_simp [hc.ne']
    norm_num
  rw [hcoef] at htail
  exact hint.trans htail

/-- The first-gap real-power Gaussian tail moment. -/
theorem polynomial_gaussian_tail_gap_moment {c p K η T : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hp : p ≤ (c / 2) * K ^ 2)
    (hKη : K ≤ η) (hηT : η ≤ T) :
    (∫ s in η..T, (s - η) * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - η ^ 2))) ≤
      (8 / c ^ 2) * (1 + η) ^ p / (1 + η) := by
  have hb : 0 < 1 + η := by linarith only [hK, hKη]
  have hh := polynomial_gaussian_tail_gap_pow_moment hc hK hp hKη hηT 1
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul] at hh
  have heq : (2 / (c * (1 + η))) * ((4 / c) * (1 + η) ^ p) =
      (8 / c ^ 2) * (1 + η) ^ p / (1 + η) := by
    field_simp [hc.ne', hb.ne']
    ring
  exact hh.trans_eq heq

/-- The second-gap real-power Gaussian tail moment. -/
theorem polynomial_gaussian_tail_gap_sq_moment {c p K η T : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hp : p ≤ (c / 2) * K ^ 2)
    (hKη : K ≤ η) (hηT : η ≤ T) :
    (∫ s in η..T, (s - η) ^ 2 * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - η ^ 2))) ≤
      (32 / c ^ 3) * (1 + η) ^ p / (1 + η) ^ 2 := by
  have hb : 0 < 1 + η := by linarith only [hK, hKη]
  have hh := polynomial_gaussian_tail_gap_pow_moment hc hK hp hKη hηT 2
  simp only [Nat.factorial_two, Nat.cast_ofNat] at hh
  have heq : 2 * (2 / (c * (1 + η))) ^ 2 * ((4 / c) * (1 + η) ^ p) =
      (32 / c ^ 3) * (1 + η) ^ p / (1 + η) ^ 2 := by
    field_simp [hc.ne', hb.ne']
    ring
  exact hh.trans_eq heq

/-- A finite backward Gaussian moment with an arbitrary natural gap power. -/
theorem backward_gaussian_gap_pow_moment {c K η : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hKη : K ≤ η) (m : ℕ) :
    (∫ s in K..η, (η - s) ^ m * Real.exp (-c * (η ^ 2 - s ^ 2))) ≤
      ((m.factorial : ℝ) * (2 / (c * (1 + η))) ^ m) * (4 / (c * (1 + η))) := by
  have hb : 0 < 1 + η := by linarith only [hK, hKη]
  let C : ℝ := (m.factorial : ℝ) * (2 / (c * (1 + η))) ^ m
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hcmp : ∀ s ∈ Icc K η,
      (η - s) ^ m * Real.exp (-c * (η ^ 2 - s ^ 2)) ≤
        C * Real.exp (-(c / 2) * (η ^ 2 - s ^ 2)) := by
    intro s hs
    have hgap : (1 + η) * (η - s) ≤ η ^ 2 - s ^ 2 := by
      have hh := mul_nonneg (sub_nonneg.mpr (hK.trans hs.1)) (sub_nonneg.mpr hs.2)
      nlinarith only [hh]
    exact gap_pow_gaussian_absorb hc hb (sub_nonneg.mpr hs.2) hgap m
  have hint := intervalIntegral.integral_mono_on (μ := volume) hKη
    ((show Continuous (fun s : ℝ => (η - s) ^ m * Real.exp (-c * (η ^ 2 - s ^ 2))) by fun_prop).intervalIntegrable K η)
    ((show Continuous (fun s : ℝ => C * Real.exp (-(c / 2) * (η ^ 2 - s ^ 2))) by fun_prop).intervalIntegrable K η) hcmp
  rw [intervalIntegral.integral_const_mul] at hint
  have hmoment := mul_le_mul_of_nonneg_left
    (backward_gaussian_moment (by positivity : 0 < c / 2) hK hKη) hC
  have hcoef : 2 / ((c / 2) * (1 + η)) = 4 / (c * (1 + η)) := by
    field_simp [hc.ne', hb.ne']
    ring
  rw [hcoef] at hmoment
  exact hint.trans hmoment

/-- The first-gap backward Gaussian moment. -/
theorem backward_gaussian_gap_moment {c K η : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hKη : K ≤ η) :
    (∫ s in K..η, (η - s) * Real.exp (-c * (η ^ 2 - s ^ 2))) ≤
      (8 / c ^ 2) / (1 + η) ^ 2 := by
  have hb : 0 < 1 + η := by linarith only [hK, hKη]
  have hh := backward_gaussian_gap_pow_moment hc hK hKη 1
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul] at hh
  have heq : (2 / (c * (1 + η))) * (4 / (c * (1 + η))) =
      (8 / c ^ 2) / (1 + η) ^ 2 := by
    field_simp [hc.ne', hb.ne']
    ring
  exact hh.trans_eq heq

/-- The second-gap backward Gaussian moment. -/
theorem backward_gaussian_gap_sq_moment {c K η : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hKη : K ≤ η) :
    (∫ s in K..η, (η - s) ^ 2 * Real.exp (-c * (η ^ 2 - s ^ 2))) ≤
      (32 / c ^ 3) / (1 + η) ^ 3 := by
  have hb : 0 < 1 + η := by linarith only [hK, hKη]
  have hh := backward_gaussian_gap_pow_moment hc hK hKη 2
  simp only [Nat.factorial_two, Nat.cast_ofNat] at hh
  have heq : 2 * (2 / (c * (1 + η))) ^ 2 * (4 / (c * (1 + η))) =
      (32 / c ^ 3) / (1 + η) ^ 3 := by
    field_simp [hc.ne', hb.ne']
    ring
  exact hh.trans_eq heq

end GiantVortex.GaussianInterval
end
