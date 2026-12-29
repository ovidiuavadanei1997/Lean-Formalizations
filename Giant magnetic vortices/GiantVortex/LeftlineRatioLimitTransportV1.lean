module

public import GiantVortex.PrivateGaussianMomentsBounds
public import GiantVortex.WeberActualModelKernel
public import GiantVortex.PrivateRawRayQuotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual finite source-ratio transport, including zero amplitude. Only
known model/normalizer values are divided out; the raw scalar is unrestricted. -/

public section

open Real Set Filter
open scoped Topology

namespace GiantVortex.LeftlineRatioLimitTransportV1

/-- Two actual ratios to the same nonzero reference yield the raw ratio to
an actual normalized nonzero profile. The finite amplitude may be zero. -/
theorem quotient_limit_of_common_reference {T : Type*} {l : Filter T} {A : ℝ}
    (ξ D M : T → ℝ) (hD : ∀ x, D x ≠ 0) (hM : ∀ x, M x ≠ 0)
    (hξ : Tendsto (fun x => ξ x / M x) l (𝓝 A))
    (hDM : Tendsto (fun x => D x / M x) l (𝓝 (1 : ℝ))) :
    Tendsto (fun x => ξ x / D x) l (𝓝 A) := by
  have ht : Tendsto (fun x => (ξ x / M x) / (D x / M x)) l (𝓝 A) := by
    have h := hξ.div hDM (one_ne_zero : (1 : ℝ) ≠ 0)
    change Tendsto (fun x => (ξ x / M x) / (D x / M x)) l (𝓝 (A / 1)) at h
    simpa only [div_one] using h
  apply ht.congr
  intro x
  field_simp [hD x, hM x]

/-- A finite ratio to a normalized profile transfers back to the same
reference. No nonzero amplitude or raw scalar is needed. -/
theorem reference_limit_of_profile_ratio {T : Type*} {l : Filter T} {A : ℝ}
    (ξ D M : T → ℝ) (hD : ∀ x, D x ≠ 0)
    (hξ : Tendsto (fun x => ξ x / D x) l (𝓝 A))
    (hDM : Tendsto (fun x => D x / M x) l (𝓝 (1 : ℝ))) :
    Tendsto (fun x => ξ x / M x) l (𝓝 A) := by
  have ht : Tendsto (fun x => (ξ x / D x) * (D x / M x)) l (𝓝 A) := by
    simpa only [mul_one] using hξ.mul hDM
  apply ht.congr
  intro x
  field_simp [hD x]

/-- Actual finite physical Gaussian normalization gives the actual profile
zero trace. This uses the genuine Gaussian limit, not a derivative of an
asymptotic estimate, and accepts every finite normalization amplitude. -/
theorem profile_tendsto_zero_of_physical_normalization
    {Y k a A : ℝ} (hk : 0 < k) (D : C(Iic (-Y), ℝ))
    (hNorm : Tendsto (fun y : Iic (-Y) => D y /
      (rpow |y.val| a * exp (-k * y.val ^ 2 / 2)))
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 A)) :
    Tendsto (WeberActualModelKernel.clamp D) atBot (𝓝 (0 : ℝ)) := by
  let M : ℝ → ℝ := fun y => rpow |y| a * exp (-k * y ^ 2 / 2)
  have hMzero : Tendsto M atBot (𝓝 (0 : ℝ)) := by
    have ht := (PrivateGaussianMoments.density_tendsto_zero a
      (show 0 < k / 2 from half_pos hk)).comp tendsto_neg_atBot_atTop
    apply ht.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    dsimp only [Function.comp_def, PrivateGaussianMoments.density, M]
    rw [abs_of_neg hy, neg_sq]
    congr 1
    congr 1
    ring
  have hNormR : Tendsto (fun t : ℝ => WeberActualModelKernel.clamp D t / M t)
      atBot (𝓝 A) := by
    have ht := hNorm.comp (PrivateRawRayQuotient.clamp_tendsto_atBot (-Y))
    apply ht.congr'
    filter_upwards [eventually_le_atBot (-Y)] with t ht
    dsimp only [Function.comp_def, WeberActualModelKernel.clamp, M]
    simp only [min_eq_left ht]
  have hProduct : Tendsto (fun t : ℝ =>
      (WeberActualModelKernel.clamp D t / M t) * M t) atBot (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using hNormR.mul hMzero
  apply hProduct.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  have hm : M t ≠ 0 := (mul_pos
    (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _) (Real.exp_pos _)).ne'
  exact div_mul_cancel₀ _ hm

end GiantVortex.LeftlineRatioLimitTransportV1

end
