module

public import GiantVortex.WeberActualKernelProducer
public import GiantVortex.PrivateGaussianMomentsBounds
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual first primitive for every bounded continuous input, without
assuming the unknown normalized perturbation is already constructed. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberActualModelKernel

private theorem density_bounded_on_tail (r : ℝ) {b κ : ℝ}
    (hb : 0 < b) (hκ : 0 < κ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, κ ≤ s → PrivateGaussianMoments.density r b s ≤ M := by
  have he : ∀ᶠ s : ℝ in atTop, PrivateGaussianMoments.density r b s < 1 :=
    (PrivateGaussianMoments.density_tendsto_zero r hb).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  have hc : ContinuousOn (PrivateGaussianMoments.density r b) (Icc κ (max κ R)) :=
    (PrivateGaussianMoments.density_continuousOn r b).mono (fun s hs => hκ.trans_le hs.1)
  obtain ⟨N, hN⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 1 N, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro s hs
  by_cases hsR : R ≤ s
  · exact (hR s hsR).le.trans (le_max_left _ _)
  · exact (hN (mem_image_of_mem _ ⟨hs, (le_of_lt (lt_of_not_ge hsR)).trans (le_max_right κ R)⟩)).trans
      (le_max_right _ _)

theorem weight_square_mul_abs (ν : ℝ) {t : ℝ} (ht : t < 0) :
    PrivateWeberModelKernel.weight ν t ^ 2 * |t| =
      PrivateGaussianMoments.density ν (1 / 2) (-t) := by
  have htp : 0 < -t := neg_pos.mpr ht
  rw [PrivateWeberModelKernel.weight_square ν ht, abs_of_neg ht]
  have hp : (-t) ^ (ν - 1) * (-t) = (-t) ^ ν := by
    rw [← rpow_add_one htp.ne', sub_add_cancel]
  dsimp only [PrivateGaussianMoments.density]
  rw [neg_sq]
  calc
    ((-t) ^ (ν - 1) * exp (-(t ^ 2) / 2)) * (-t) =
        ((-t) ^ (ν - 1) * (-t)) * exp (-(1 / 2) * t ^ 2) := by
          rw [show -(t ^ 2) / 2 = -(1 / 2 : ℝ) * t ^ 2 by ring]
          ring
    _ = (-t) ^ ν * exp (-(1 / 2) * t ^ 2) := by rw [hp]

theorem exists_square_weight_bound {ν κ : ℝ} (hκone : 1 ≤ κ)
    (D : C(Iic (-κ), ℝ))
    (hD : ∀ y : Iic (-κ), 0 < D y ∧
      D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≤ -κ →
      clamp D t ^ 2 * sqrt (1 + t ^ 2) ≤ C := by
  have hκpos : 0 < κ := zero_lt_one.trans_le hκone
  obtain ⟨M, hMpos, hM⟩ := density_bounded_on_tail ν (b := (1 / 2 : ℝ)) (by norm_num) hκpos
  refine ⟨(162 / 49 : ℝ) * M, mul_pos (by norm_num) hMpos, ?_⟩
  intro t ht
  have htneg : t < 0 := ht.trans_lt (neg_neg_of_pos hκpos)
  have htκ : κ ≤ -t := by linarith only [ht]
  have habs : 1 ≤ |t| := by rw [abs_of_neg htneg]; exact hκone.trans htκ
  have hu : clamp D t ^ 2 ≤ (81 / 49 : ℝ) * PrivateWeberModelKernel.weight ν t ^ 2 := by
    rw [clamp_apply D ht]
    have hwp : 0 ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν t :=
      mul_nonneg (by norm_num) (PrivateWeberModelKernel.weight_pos ν htneg).le
    have hh := (sq_le_sq₀ (hD ⟨t, ht⟩).1.le hwp).2 (hD ⟨t, ht⟩).2
    calc
      D ⟨t, ht⟩ ^ 2 ≤ ((9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν t) ^ 2 := hh
      _ = (81 / 49 : ℝ) * PrivateWeberModelKernel.weight ν t ^ 2 := by ring
  calc
    clamp D t ^ 2 * sqrt (1 + t ^ 2) ≤
        ((81 / 49 : ℝ) * PrivateWeberModelKernel.weight ν t ^ 2) * sqrt (1 + t ^ 2) :=
      mul_le_mul_of_nonneg_right hu (sqrt_nonneg _)
    _ ≤ ((81 / 49 : ℝ) * PrivateWeberModelKernel.weight ν t ^ 2) * (2 * |t|) :=
      mul_le_mul_of_nonneg_left (sqrt_one_add_square_le_two_abs habs)
        (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = (162 / 49 : ℝ) * PrivateGaussianMoments.density ν (1 / 2) (-t) := by
      rw [← weight_square_mul_abs ν htneg]
      ring
    _ ≤ (162 / 49 : ℝ) * M := mul_le_mul_of_nonneg_left (hM (-t) htκ) (by norm_num)

@[expose] noncomputable def extendBCF {c : ℝ} (f : Iic c →ᵇ ℝ) (t : ℝ) : ℝ :=
  f ⟨min t c, min_le_right t c⟩

theorem extendBCF_continuous {c : ℝ} (f : Iic c →ᵇ ℝ) : Continuous (extendBCF f) :=
  f.continuous.comp ((continuous_id.min continuous_const).subtype_mk _)

theorem extendBCF_abs_le_norm {c : ℝ} (f : Iic c →ᵇ ℝ) (t : ℝ) :
    |extendBCF f t| ≤ ‖f‖ := f.norm_coe_le_norm _

theorem first_integrand_integrable {ν κ X : ℝ} (hκone : 1 ≤ κ) (hX : κ ≤ X)
    (D : C(Iic (-κ), ℝ))
    (hD : ∀ y : Iic (-κ), 0 < D y ∧
      D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y)
    (q : C(Iic (-X), ℝ))
    (hq : IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)))
    (f : Iic (-X) →ᵇ ℝ) :
    IntegrableOn (fun t : ℝ => clamp D t ^ 2 * clamp q t * extendBCF f t) (Iic (-X)) := by
  obtain ⟨C, hC, hbound⟩ := exists_square_weight_bound hκone D hD
  have hcont : Continuous (fun t : ℝ => clamp D t ^ 2 * clamp q t * extendBCF f t) :=
    (((clamp_continuous D).pow 2).mul (clamp_continuous q)).mul (extendBCF_continuous f)
  apply (hq.const_mul (C * ‖f‖)).mono' hcont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have htκ : t ≤ -κ := ht.trans (neg_le_neg hX)
  have hsqrt : 0 < sqrt (1 + t ^ 2) := sqrt_pos.2 (by positivity)
  have hd : clamp D t ^ 2 ≤ C * (sqrt (1 + t ^ 2))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hsqrt).2 (hbound t htκ)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    clamp D t ^ 2 * |clamp q t| * |extendBCF f t| ≤
        (C * (sqrt (1 + t ^ 2))⁻¹) * |clamp q t| * ‖f‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
        (extendBCF_abs_le_norm f t) (abs_nonneg _) (by positivity)
    _ = (C * ‖f‖) * ((sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) := by ring

/-- Closed-ray cumulative FTC for an arbitrary globally continuous integrand. -/
theorem cumulative_hasDerivWithinAt {c : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Iic c)) (hc : Continuous g) {x : ℝ} (hx : x ≤ c) :
    HasDerivWithinAt (fun y : ℝ => ∫ t : ℝ in Iic y, g t) (g x) (Iic c) x := by
  have hi := hc.intervalIntegrable (μ := volume) c x
  have hfinite := intervalIntegral.integral_hasDerivAt_right hi
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd := (hasDerivAt_const x (∫ t : ℝ in Iic c, g t)).add hfinite
  simp only [zero_add] at hd
  apply hd.hasDerivWithinAt.congr_of_mem ?_ hx
  intro y hy
  have hdiff := intervalIntegral.integral_Iic_sub_Iic hg (hg.mono_set (Iic_subset_Iic.mpr hy))
  change (∫ t : ℝ in Iic y, g t) =
    (∫ t : ℝ in Iic c, g t) + ∫ t : ℝ in c..y, g t
  linarith only [hdiff]

theorem first_primitive_hasDerivWithinAt {ν κ X : ℝ} (hκone : 1 ≤ κ) (hX : κ ≤ X)
    (D : C(Iic (-κ), ℝ))
    (hD : ∀ y : Iic (-κ), 0 < D y ∧
      D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y)
    (q : C(Iic (-X), ℝ))
    (hq : IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)))
    (f : Iic (-X) →ᵇ ℝ) {x : ℝ} (hx : x ≤ -X) :
    HasDerivWithinAt
      (fun y : ℝ => ∫ t : ℝ in Iic y, clamp D t ^ 2 * clamp q t * extendBCF f t)
      (clamp D x ^ 2 * clamp q x * extendBCF f x) (Iic (-X)) x := by
  exact cumulative_hasDerivWithinAt (first_integrand_integrable hκone hX D hD q hq f)
    ((((clamp_continuous D).pow 2).mul (clamp_continuous q)).mul (extendBCF_continuous f)) hx

end GiantVortex.WeberActualModelKernel

end
