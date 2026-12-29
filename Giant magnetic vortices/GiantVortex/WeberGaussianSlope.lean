module

public import GiantVortex.WeberGaussianOmega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual D-square Gaussian first moment and the literal Volterra slope.
The first moment is bounded for arbitrary BCF input before applying it to
the produced normalized fixed point. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberGaussianMass

open WeberActualModelKernel PrivateGaussianMoments

theorem negative_density_integrable (p : ℝ) {b x : ℝ} (hb : 0 < b) (hx : x < 0) :
    IntegrableOn (fun t : ℝ => density p b (-t)) (Iic x) := by
  have hi := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
    (Homeomorph.neg ℝ).measurableEmbedding).2 (density_integrableOn p hb (neg_pos.mpr hx))
  have hs : (fun t : ℝ => -t) ⁻¹' Ici (-x) = Iic x := by
    ext t
    change -x ≤ -t ↔ t ≤ x
    exact neg_le_neg_iff
  rw [hs] at hi
  exact hi

theorem negative_density_integral (p b x : ℝ) :
    (∫ t : ℝ in Iic x, density p b (-t)) = zeroth p b (-x) := by
  rw [integral_comp_neg_Iic, ← integral_Ici_eq_integral_Ioi]
  rfl

theorem model_square_gaussian (ν c : ℝ) {t : ℝ} (ht : t < 0) :
    PrivateWeberModelKernel.weight ν t ^ 2 * exp (-c * t ^ 2) =
      density (ν - 1) (c + 1 / 2) (-t) := by
  rw [PrivateWeberModelKernel.weight_square ν ht]
  dsimp only [density]
  rw [neg_sq, mul_assoc, ← exp_add]
  congr 2
  ring

theorem density_sub_one (p b : ℝ) {r : ℝ} (hr : 0 < r) :
    density (p - 1) b r = density p b r / r := by
  dsimp only [density]
  rw [rpow_sub_one hr.ne']
  ring

theorem model_gaussian_tail_scale (ν c : ℝ) {x : ℝ} (hx : x < 0) :
    density (ν - 2) (c + 1 / 2) (-x) =
      PrivateWeberModelKernel.weight ν x ^ 2 * exp (-c * x ^ 2) / |x| := by
  rw [show ν - 2 = (ν - 1) - 1 by ring, density_sub_one _ _ (neg_pos.mpr hx),
    ← model_square_gaussian ν c hx, abs_of_neg hx]

theorem first_slope_gaussian_bound {ν κ X c Cq : ℝ}
    (hc : 0 < c) (hCq : 0 < Cq) (hκone : 1 ≤ κ) (hX : κ ≤ X)
    (D : C(Iic (-κ), ℝ))
    (hD : ∀ y : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y ≤ D y ∧
      0 < D y ∧ D y ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν y)
    (q : C(Iic (-X), ℝ))
    (hq : ∀ t : Iic (-X), |q t| ≤ Cq * exp (-c * (t : ℝ) ^ 2))
    (f : Iic (-X) →ᵇ ℝ) {x : ℝ} (hx : x ≤ -X)
    (hcut : |ν - 2| ≤ (c + 1 / 2) * x ^ 2) :
    |(clamp D x ^ 2)⁻¹ *
      ∫ t : ℝ in Iic x, clamp D t ^ 2 * clamp q t * extendBCF f t| ≤
      ((81 / 25 : ℝ) * Cq * ‖f‖ / (c + 1 / 2)) * exp (-c * x ^ 2) / |x| := by
  have hb : 0 < c + 1 / 2 := by linarith only [hc]
  have hXone := hκone.trans hX
  have hXpos : 0 < X := zero_lt_one.trans_le hXone
  have hxneg : x < 0 := hx.trans_lt (neg_neg_of_pos hXpos)
  have hxκ : x ≤ -κ := hx.trans (neg_le_neg hX)
  have hwpos := PrivateWeberModelKernel.weight_pos ν hxneg
  have hqint := (weighted_gaussian_mass_bound hc hCq hXone q hq (x := -X) le_rfl).1
  have hgint := (first_integrand_integrable hκone hX D (fun y => (hD y).2) q hqint f).mono_set
    (Iic_subset_Iic.mpr hx)
  have hmajor := (negative_density_integrable (ν - 1) hb hxneg).const_mul
    ((81 / 49 : ℝ) * Cq * ‖f‖)
  have hpoint : ∀ t : ℝ, t ≤ x →
      ‖clamp D t ^ 2 * clamp q t * extendBCF f t‖ ≤
        ((81 / 49 : ℝ) * Cq * ‖f‖) * density (ν - 1) (c + 1 / 2) (-t) := by
    intro t ht
    have htκ : t ≤ -κ := ht.trans hxκ
    have htX : t ≤ -X := ht.trans hx
    have htneg : t < 0 := ht.trans_lt hxneg
    have hd : clamp D t ^ 2 ≤ (81 / 49 : ℝ) * PrivateWeberModelKernel.weight ν t ^ 2 := by
      rw [clamp_apply D htκ]
      have hh := (sq_le_sq₀ (hD ⟨t, htκ⟩).2.1.le
        (mul_nonneg (by norm_num) (PrivateWeberModelKernel.weight_pos ν htneg).le)).2
          (hD ⟨t, htκ⟩).2.2
      calc
        D ⟨t, htκ⟩ ^ 2 ≤ ((9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν t) ^ 2 := hh
        _ = (81 / 49 : ℝ) * PrivateWeberModelKernel.weight ν t ^ 2 := by ring
    have hqt : |clamp q t| ≤ Cq * exp (-c * t ^ 2) := by
      rw [clamp_apply q htX]
      exact hq ⟨t, htX⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      clamp D t ^ 2 * |clamp q t| * |extendBCF f t| ≤
          ((81 / 49 : ℝ) * PrivateWeberModelKernel.weight ν t ^ 2) *
            (Cq * exp (-c * t ^ 2)) * ‖f‖ :=
        mul_le_mul (mul_le_mul hd hqt (abs_nonneg _) (by positivity))
          (extendBCF_abs_le_norm f t) (abs_nonneg _) (by positivity)
      _ = ((81 / 49 : ℝ) * Cq * ‖f‖) * density (ν - 1) (c + 1 / 2) (-t) := by
        rw [← model_square_gaussian ν c htneg]
        ring
  have hJ : ‖∫ t : ℝ in Iic x, clamp D t ^ 2 * clamp q t * extendBCF f t‖ ≤
      ((81 / 49 : ℝ) * Cq * ‖f‖) * zeroth (ν - 1) (c + 1 / 2) (-x) := by
    calc
      _ ≤ ∫ t : ℝ in Iic x, ‖clamp D t ^ 2 * clamp q t * extendBCF f t‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in Iic x, ((81 / 49 : ℝ) * Cq * ‖f‖) *
          density (ν - 1) (c + 1 / 2) (-t) := by
        apply integral_mono_ae hgint.norm hmajor
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        exact hpoint t ht
      _ = ((81 / 49 : ℝ) * Cq * ‖f‖) * zeroth (ν - 1) (c + 1 / 2) (-x) := by
        rw [integral_const_mul, negative_density_integral]
  have hcut' : |(ν - 1) - 1| ≤ (c + 1 / 2) * (-x) ^ 2 := by
    simpa only [show ν - 1 - 1 = ν - 2 by ring, neg_sq] using hcut
  have hmoment := (zeroth_bounds_of_cutoff (ν - 1) hb le_rfl le_rfl (neg_pos.mpr hxneg) hcut').2
  have hlower : (25 / 49 : ℝ) * PrivateWeberModelKernel.weight ν x ^ 2 ≤ clamp D x ^ 2 := by
    rw [clamp_apply D hxκ]
    have hlp : 0 ≤ (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν x := mul_nonneg (by norm_num) hwpos.le
    have hh := (sq_le_sq₀ hlp (hD ⟨x, hxκ⟩).2.1.le).2 (hD ⟨x, hxκ⟩).1
    calc
      (25 / 49 : ℝ) * PrivateWeberModelKernel.weight ν x ^ 2 =
          ((5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν x) ^ 2 := by ring
      _ ≤ D ⟨x, hxκ⟩ ^ 2 := hh
  have hJfinal : ‖∫ t : ℝ in Iic x, clamp D t ^ 2 * clamp q t * extendBCF f t‖ ≤
      clamp D x ^ 2 * (((81 / 25 : ℝ) * Cq * ‖f‖ / (c + 1 / 2)) * exp (-c * x ^ 2) / |x|) := by
    calc
      _ ≤ ((81 / 49 : ℝ) * Cq * ‖f‖) * (density ((ν - 1) - 1) (c + 1 / 2) (-x) / (c + 1 / 2)) :=
        hJ.trans (mul_le_mul_of_nonneg_left hmoment (by positivity))
      _ = ((25 / 49 : ℝ) * PrivateWeberModelKernel.weight ν x ^ 2) *
          (((81 / 25 : ℝ) * Cq * ‖f‖ / (c + 1 / 2)) * exp (-c * x ^ 2) / |x|) := by
        rw [show ν - 1 - 1 = ν - 2 by ring, model_gaussian_tail_scale ν c hxneg]
        ring
      _ ≤ clamp D x ^ 2 *
          (((81 / 25 : ℝ) * Cq * ‖f‖ / (c + 1 / 2)) * exp (-c * x ^ 2) / |x|) :=
        mul_le_mul_of_nonneg_right hlower (by positivity)
  have hdpos : 0 < clamp D x ^ 2 := sq_pos_of_pos (clamp_pos D (fun y => (hD y).2.1) x)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hdpos.le), ← div_eq_inv_mul]
  apply (div_le_iff₀ hdpos).2
  simpa only [Real.norm_eq_abs, mul_comm] using hJfinal

end GiantVortex.WeberGaussianMass

end
