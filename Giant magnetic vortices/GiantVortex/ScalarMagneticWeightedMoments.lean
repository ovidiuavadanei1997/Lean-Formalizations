module

public import GiantVortex.GaussianIntervalGapMoments
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Generic Gaussian moment transfers and elementary finite gauge kernel estimates. -/

public section
open Set MeasureTheory
namespace GiantVortex.MagneticWeighted

theorem exp_split (c K x s : ℝ) :
    Real.exp (-c * (s ^ 2 - K ^ 2)) =
      Real.exp (-c * (x ^ 2 - K ^ 2)) * Real.exp (-c * (s ^ 2 - x ^ 2)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Transfer a proved finite Gaussian gap moment to an absolute integral bound. -/
theorem integral_le_of_gap_moment {G F : ℝ → ℝ} {C M c p K T x B : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hx : 1 ≤ x) (hxT : x ≤ T) (m : ℕ)
    (hG : ∀ s ∈ Icc x T, |G s| ≤ C * (s - x) ^ m)
    (hF : ∀ s ∈ Icc x T,
      |F s| ≤ M * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2)))
    (hMoment : (∫ s in x..T, (s - x) ^ m * (1 + s) ^ (p + 1) *
      Real.exp (-c * (s ^ 2 - x ^ 2))) ≤ B) :
    |∫ s in x..T, G s * F s| ≤ C * M * Real.exp (-c * (x ^ 2 - K ^ 2)) * B := by
  have hb : ∀ s ∈ Icc x T, 0 < 1 + s := fun _ hs => by linarith only [hx, hs.1]
  have hpow : ContinuousOn (fun s : ℝ => (1 + s) ^ (p + 1)) (Icc x T) :=
    (continuousOn_const.add continuousOn_id).rpow_const (fun s hs => Or.inl (hb s hs).ne')
  have hpoint : ∀ s ∈ Icc x T, |G s * F s| ≤
      (C * M * Real.exp (-c * (x ^ 2 - K ^ 2))) *
        ((s - x) ^ m * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - x ^ 2))) :=
    fun s hs => (abs_mul (G s) (F s)).trans_le
      ((mul_le_mul (hG s hs) (hF s hs) (abs_nonneg _) ((abs_nonneg _).trans (hG s hs))).trans_eq
        (by linear_combination (C * M * (s - x) ^ m * (1 + s) ^ (p + 1)) * exp_split c K x s))
  have hupper : ContinuousOn (fun s : ℝ => (C * M * Real.exp (-c * (x ^ 2 - K ^ 2))) *
      ((s - x) ^ m * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - x ^ 2)))) (Icc x T) :=
    continuousOn_const.mul ((((continuousOn_id.sub continuousOn_const).pow m).mul hpow).mul
      (show Continuous (fun s : ℝ => Real.exp (-c * (s ^ 2 - x ^ 2))) by fun_prop).continuousOn)
  have habs := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun s => G s * F s)
    hxT (Filter.Eventually.of_forall (fun s hs => by
      simpa only [Real.norm_eq_abs] using hpoint s ⟨hs.1.le, hs.2⟩))
    (hupper.intervalIntegrable_of_Icc hxT)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at habs
  exact habs.trans (mul_le_mul_of_nonneg_left hMoment (by positivity))

theorem gauge_kernel_bounds {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hvu : v ≤ u) :
    0 ≤ v - v ^ 2 / (2 * u) ∧ v - v ^ 2 / (2 * u) ≤ v := by
  have hq : 0 ≤ v ^ 2 / (2 * u) := by positivity
  have hqv : v ^ 2 / (2 * u) ≤ v :=
    (div_le_iff₀ (by positivity : 0 < 2 * u)).mpr
      (by nlinarith only [mul_nonneg hv (sub_nonneg.mpr hvu), sq_nonneg v])
  exact ⟨sub_nonneg.mpr hqv, sub_le_self v hq⟩

theorem gauge_kernel_abs_le {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hvu : v ≤ u) :
    |v - v ^ 2 / (2 * u)| ≤ v :=
  (abs_of_nonneg (gauge_kernel_bounds hu hv hvu).1).trans_le (gauge_kernel_bounds hu hv hvu).2

theorem gauge_velocity_kernel_abs_le {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (htu : t ≤ u) :
    |-(1 / 2 : ℝ) - t ^ 2 / (2 * u ^ 2)| ≤ 1 := by
  have hq : 0 ≤ t ^ 2 / (2 * u ^ 2) := by positivity
  have hqhalf : t ^ 2 / (2 * u ^ 2) ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity : 0 < 2 * u ^ 2)).mpr
      (by nlinarith only [pow_le_pow_left₀ ht htu 2])
  exact abs_le.mpr ⟨by linarith only [hqhalf], by linarith only [hq]⟩

theorem gap_moment_normalized_value {c p K x T : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (hp : p ≤ (c / 2) * K ^ 2) (hKx : K ≤ x) (hxT : x ≤ T) :
    (∫ s in x..T, (s - x) * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - x ^ 2))) ≤
      (8 / c ^ 2 / K) * (1 + x) ^ p := by
  exact (GaussianInterval.polynomial_gaussian_tail_gap_moment hc hK hp hKx hxT).trans
    ((div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith only [hK, hKx]) p))
      (lt_of_lt_of_le zero_lt_one hK) (by linarith only [hKx] : K ≤ 1 + x)).trans_eq (by ring))

theorem tail_moment_normalized_velocity {c p K x T : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (hp : p ≤ (c / 2) * K ^ 2) (hKx : K ≤ x) (hxT : x ≤ T) :
    (∫ s in x..T, (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - x ^ 2))) ≤
      (2 / c / K) * (1 + x) * (1 + x) ^ p := by
  have hp' : p ≤ c * K ^ 2 := by nlinarith only [hp, mul_nonneg hc.le (sq_nonneg K)]
  have hb : 0 < 1 + x := by linarith only [hK, hKx]
  have hcoef : 2 / c ≤ (2 / c / K) * (1 + x) :=
    (div_le_iff₀ hb).mp (div_le_div_of_nonneg_left (by positivity)
      (lt_of_lt_of_le zero_lt_one hK) (by linarith only [hKx] : K ≤ 1 + x))
  exact (GaussianInterval.polynomial_gaussian_tail_moment hc hK hp' hKx hxT).trans
    (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hb.le p))

theorem gap_sq_moment_normalized_value {c p K x T : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (hp : p ≤ (c / 2) * K ^ 2) (hKx : K ≤ x) (hxT : x ≤ T) :
    (∫ s in x..T, (s - x) ^ 2 * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - x ^ 2))) ≤
      (32 / c ^ 3) * (1 + x) ^ p := by
  have hb : 1 ≤ (1 + x) ^ 2 := by nlinarith only [hK, hKx, sq_nonneg x]
  exact (GaussianInterval.polynomial_gaussian_tail_gap_sq_moment hc hK hp hKx hxT).trans
    ((div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith only [hK, hKx]) p))
      zero_lt_one hb).trans_eq (div_one _))

theorem gap_moment_normalized_velocity {c p K x T : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (hp : p ≤ (c / 2) * K ^ 2) (hKx : K ≤ x) (hxT : x ≤ T) :
    (∫ s in x..T, (s - x) * (1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - x ^ 2))) ≤
      (8 / c ^ 2) * (1 + x) * (1 + x) ^ p := by
  have hb : 1 ≤ 1 + x := by linarith only [hK, hKx]
  have hcoef : 8 / c ^ 2 ≤ (8 / c ^ 2) * (1 + x) :=
    (mul_one (8 / c ^ 2)).symm.trans_le (mul_le_mul_of_nonneg_left hb (by positivity))
  exact (GaussianInterval.polynomial_gaussian_tail_gap_moment hc hK hp hKx hxT).trans
    (((div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (Real.rpow_nonneg (le_trans zero_le_one hb) p))
      zero_lt_one hb).trans_eq (div_one _)).trans
      (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (le_trans zero_le_one hb) p)))

theorem gauge_difference_kernel_abs_le {R u v : ℝ} (hR : 0 < R) (hRu : R ≤ 2 * u) :
    |-(v ^ 2 / (2 * u))| ≤ (1 / R) * v ^ 2 := by
  rw [abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg v) (le_trans hR.le hRu))]
  exact (div_le_div_of_nonneg_left (sq_nonneg v) hR hRu).trans_eq (by ring)

theorem gauge_velocity_difference_kernel_abs_le {R u v : ℝ} (hR : 0 < R)
    (hRu : R ≤ 2 * u) (hv : 0 ≤ v) (hvu : v ≤ u) :
    |v / u - v ^ 2 / (2 * u ^ 2)| ≤ (2 / R) * v := by
  have hu : 0 < u := by linarith only [hR, hRu]
  have hb := gauge_kernel_bounds hu hv hvu
  have heq : v / u - v ^ 2 / (2 * u ^ 2) = (v - v ^ 2 / (2 * u)) / u := by
    field_simp
  rw [heq, abs_of_nonneg (div_nonneg hb.1 hu.le)]
  exact (div_le_div_of_nonneg_right hb.2 hu.le).trans
    ((div_le_div_of_nonneg_left hv (half_pos hR) (by linarith only [hRu])).trans_eq (by ring))

end GiantVortex.MagneticWeighted
end
