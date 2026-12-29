module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gaussian bounds and continuity for primitives on the negative ray.
These estimates apply successively to the magnetic slope and affine remainder. -/
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.Midpoint

private theorem half_gaussian {f : ℝ → ℝ} {a d y : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hy : y ≤ 0) (h : ∀ t ≤ 0, |f t| ≤ a * Real.exp (-d * t ^ 2)) :
    ∀ᵐ t ∂volume.restrict (Iic y),
      ‖f t‖ ≤ (a * Real.exp (-(d/2) * y ^ 2)) * Real.exp (-(d/2) * t ^ 2) := by
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have ht' : t ≤ y := ht
  rw [Real.norm_eq_abs, mul_assoc, ← Real.exp_add]
  refine (h t (ht'.trans hy)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le)
  nlinarith only [mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr ht')
    (show 0 ≤ -t-y by linarith only [ht', hy]))]

theorem integrate_left {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
    {K : Set ι} {f g : ι → ℝ → ℝ} {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hc : ∀ i ∈ K, Continuous (f i))
    (hpar : ∀ t ≤ 0, ContinuousOn (fun i => f i t) K)
    (hb : ∀ i ∈ K, ∀ t ≤ 0, |f i t| ≤ a * Real.exp (-d * t ^ 2))
    (hdiff : ∀ i ∈ K, ∀ t, HasDerivAt (g i) (f i t) t)
    (hl : ∀ i ∈ K, Tendsto (g i) atBot (𝓝 0)) :
    (∀ i ∈ K, ∀ y ≤ 0, g i y = ∫ t in Iic y, f i t) ∧
    (∀ y ≤ 0, ContinuousOn (fun i => g i y) K) ∧
    ∃ B : ℝ, 0 < B ∧ ∀ i ∈ K, ∀ y ≤ 0,
      |g i y| ≤ B * Real.exp (-(d/2) * y ^ 2) := by
  let G := fun t : ℝ => Real.exp (-(d/2) * t ^ 2)
  have hi : Integrable G := integrable_exp_neg_mul_sq (half_pos hd)
  have hnn : 0 ≤ G := fun _ => (Real.exp_pos _).le
  have hma (y : ℝ) : Integrable (fun t => (a * G y) * G t) (volume.restrict (Iic y)) :=
    (hi.const_mul (a * G y)).integrableOn
  have he (i : ι) (h : i ∈ K) (y : ℝ) (hy : y ≤ 0) :
      g i y = ∫ t in Iic y, f i t := by
    have hfi : IntegrableOn (f i) (Iic y) :=
      (hma y).mono' (hc i h).aestronglyMeasurable (half_gaussian ha hd hy (hb i h))
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hdiff i h t) hfi (hl i h), sub_zero]
  refine ⟨he, ?_, ?_⟩
  · intro y hy
    refine ContinuousOn.congr (f := fun i => ∫ t in Iic y, f i t) ?_ (fun i h => he i h y hy)
    apply continuousOn_of_dominated (fun i h => (hc i h).aestronglyMeasurable)
      (fun i h => half_gaussian ha hd hy (hb i h)) (hma y)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact hpar t (le_trans ht hy)
  · have hn := integral_nonneg (μ := volume) hnn
    refine ⟨a * ((∫ t, G t) + 1), mul_pos ha (by linarith), fun i h y hy => ?_⟩
    rw [he i h y hy, ← Real.norm_eq_abs]
    have hbound := norm_integral_le_of_norm_le (hma y) (half_gaussian ha hd hy (hb i h))
    refine hbound.trans ?_
    rw [integral_const_mul]
    have hle : (∫ t in Iic y, G t) ≤ (∫ t, G t) + 1 :=
      (setIntegral_le_integral hi (Eventually.of_forall hnn)).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hle (mul_nonneg ha.le (hnn y))).trans_eq
      (by change a * G y * _ = _ * G y; ring)

end GiantVortex.Midpoint
end
