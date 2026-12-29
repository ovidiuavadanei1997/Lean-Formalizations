module

public import GiantVortex.WeberActualFirstPrimitive
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Literal Gaussian weighted mass with constants before the perturbation ray. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberGaussianMass

open WeberActualModelKernel PrivateGaussianMoments

@[expose] noncomputable def mass {X : ℝ} (q : C(Iic (-X), ℝ)) (x : ℝ) : ℝ :=
  ∫ t : ℝ in Iic x, (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|

theorem mass_nonneg {X : ℝ} (q : C(Iic (-X), ℝ)) (x : ℝ) : 0 ≤ mass q x :=
  setIntegral_nonneg measurableSet_Iic
    (fun _t _ => mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (abs_nonneg _))

theorem negative_gaussian_first_moment_integrable {c x : ℝ} (hc : 0 < c) (hx : x < 0) :
    IntegrableOn (fun t : ℝ => (-t) * exp (-c * t ^ 2)) (Iic x) := by
  have hi := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
    (Homeomorph.neg ℝ).measurableEmbedding).2
      (density_integrableOn (1 : ℝ) hc (neg_pos.mpr hx))
  have hs : (fun t : ℝ => -t) ⁻¹' Ici (-x) = Iic x := by
    ext t
    change -x ≤ -t ↔ t ≤ x
    exact neg_le_neg_iff
  rw [hs] at hi
  simpa only [Function.comp_def, density, rpow_one, neg_sq] using hi

theorem negative_gaussian_first_moment {c x : ℝ} (hc : 0 < c) (hx : x < 0) :
    (∫ t : ℝ in Iic x, (-t) * exp (-c * t ^ 2)) = exp (-c * x ^ 2) / (2 * c) := by
  have href := integral_comp_neg_Iic x (density (1 : ℝ) c)
  rw [← integral_Ici_eq_integral_Ioi] at href
  have href' : (∫ t : ℝ in Iic x, (-t) * exp (-c * t ^ 2)) =
      ∫ s : ℝ in Ici (-x), density (1 : ℝ) c s := by
    simpa only [density, rpow_one, neg_sq] using href
  have hflux := flux_integral (1 : ℝ) hc (neg_pos.mpr hx)
  simp only [sub_self, zero_mul, sub_zero, integral_const_mul,
    density, rpow_zero, one_mul, neg_sq] at hflux
  rw [href']
  apply (eq_div_iff (mul_ne_zero (by norm_num) hc.ne')).2
  simpa only [density, rpow_one, mul_comm] using hflux

theorem inverse_sqrt_le_abs_div_square {x t : ℝ} (hx : x < 0) (htx : t ≤ x) :
    (sqrt (1 + t ^ 2))⁻¹ ≤ (-t) / x ^ 2 := by
  have ht : t < 0 := htx.trans_lt hx
  have htpos : 0 < -t := neg_pos.mpr ht
  have hxpos : 0 < -x := neg_pos.mpr hx
  have hsqrt : -t ≤ sqrt (1 + t ^ 2) := by
    rw [← abs_of_neg ht]
    exact abs_le_sqrt (by linarith only [sq_nonneg t])
  have hsq : x ^ 2 ≤ t ^ 2 := by
    simpa only [neg_sq] using (sq_le_sq₀ hxpos.le htpos.le).2 (neg_le_neg htx)
  calc
    (sqrt (1 + t ^ 2))⁻¹ ≤ (-t)⁻¹ := inv_anti₀ htpos hsqrt
    _ ≤ (-t) / x ^ 2 := by
      rw [← one_div]
      apply (div_le_div_iff₀ htpos (sq_pos_of_ne_zero hx.ne)).2
      nlinarith only [hsq]

theorem weighted_gaussian_mass_bound {c Cq X x : ℝ}
    (hc : 0 < c) (_hCq : 0 < Cq) (hX : 1 ≤ X)
    (q : C(Iic (-X), ℝ))
    (hq : ∀ t : Iic (-X), |q t| ≤ Cq * exp (-c * (t : ℝ) ^ 2))
    (hx : x ≤ -X) :
    IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic x) ∧
    mass q x ≤ Cq * exp (-c * x ^ 2) / (2 * c * |x| ^ 2) := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hxneg : x < 0 := hx.trans_lt (neg_neg_of_pos hXpos)
  have hmajor := (negative_gaussian_first_moment_integrable hc hxneg).const_mul (Cq / x ^ 2)
  have hpoint : ∀ t : ℝ, t ≤ x →
      (sqrt (1 + t ^ 2))⁻¹ * |clamp q t| ≤
        (Cq / x ^ 2) * ((-t) * exp (-c * t ^ 2)) := by
    intro t ht
    have htray : t ≤ -X := ht.trans hx
    have hqbound : |clamp q t| ≤ Cq * exp (-c * t ^ 2) := by
      rw [clamp_apply q htray]
      exact hq ⟨t, htray⟩
    calc
      (sqrt (1 + t ^ 2))⁻¹ * |clamp q t| ≤
          ((-t) / x ^ 2) * (Cq * exp (-c * t ^ 2)) :=
        mul_le_mul (inverse_sqrt_le_abs_div_square hxneg ht) hqbound
          (abs_nonneg _) (div_nonneg (neg_nonneg.mpr (ht.trans hxneg.le)) (sq_nonneg _))
      _ = (Cq / x ^ 2) * ((-t) * exp (-c * t ^ 2)) := by ring
  have hweightc : Continuous (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹) :=
    ((continuous_const.add (continuous_id.pow 2)).sqrt).inv₀
      (fun t => (sqrt_pos.2 (by positivity : 0 < 1 + t ^ 2)).ne')
  have hcont := hweightc.mul (clamp_continuous q).abs
  have hi : IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic x) := by
    apply hmajor.mono' hcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (abs_nonneg _))]
    exact hpoint t ht
  refine ⟨hi, ?_⟩
  calc
    mass q x ≤ (Cq / x ^ 2) * ∫ t : ℝ in Iic x, (-t) * exp (-c * t ^ 2) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hi hmajor measurableSet_Iic (fun t ht => hpoint t ht)
    _ = Cq * exp (-c * x ^ 2) / (2 * c * |x| ^ 2) := by
      rw [negative_gaussian_first_moment hc hxneg, sq_abs]
      ring

theorem total_mass_bound {c Cq X : ℝ} (hc : 0 < c) (hCq : 0 < Cq) (hX : 1 ≤ X)
    (q : C(Iic (-X), ℝ))
    (hq : ∀ t : Iic (-X), |q t| ≤ Cq * exp (-c * (t : ℝ) ^ 2)) :
    16 * mass q (-X) ≤ 8 * Cq / c := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hsq : 1 ≤ X ^ 2 := by nlinarith only [hX]
  have hexp : exp (-c * X ^ 2) ≤ X ^ 2 := by
    calc
      exp (-c * X ^ 2) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg X))
      _ ≤ X ^ 2 := hsq
  have hb := (weighted_gaussian_mass_bound hc hCq hX q hq (x := -X) le_rfl).2
  simp only [neg_sq, abs_neg, sq_abs] at hb
  have hbase : mass q (-X) ≤ Cq / (2 * c) := by
    calc
      mass q (-X) ≤ Cq * exp (-c * X ^ 2) / (2 * c * X ^ 2) := hb
      _ ≤ Cq * X ^ 2 / (2 * c * X ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hCq.le) (by positivity)
      _ = Cq / (2 * c) := by field_simp [hXpos.ne']
  calc
    16 * mass q (-X) ≤ 16 * (Cq / (2 * c)) :=
      mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ = 8 * Cq / c := by ring

end GiantVortex.WeberGaussianMass

end
