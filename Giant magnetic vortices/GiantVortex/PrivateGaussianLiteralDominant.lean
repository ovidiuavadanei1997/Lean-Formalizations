module

public import GiantVortex.PrivateGrowingGaussianEndpointExplicit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform Gaussian error for the literal integral companion, without renormalization. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PrivateGaussianLiteralDominant

open PrivateGrowingGaussianEndpoint

@[expose] noncomputable def recessiveScale (a r : ℝ) : ℝ :=
  r ^ a * exp (-(r ^ 2) / 4)

@[expose] noncomputable def dominantScale (a r : ℝ) : ℝ :=
  r ^ (-a - 1) * exp (r ^ 2 / 4)

theorem recessiveScale_pos (a : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < recessiveScale a r := mul_pos (rpow_pos_of_pos hr a) (exp_pos _)

theorem inverse_square_relative_bound {z : ℝ} (hz : |z - 1| ≤ 1 / 2) :
    |z⁻¹ ^ 2 - 1| ≤ 10 * |z - 1| := by
  have hzlo : 1 / 2 ≤ z := by linarith only [(abs_le.mp hz).1]
  have hzhi : z ≤ 3 / 2 := by linarith only [(abs_le.mp hz).2]
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num) hzlo
  have hsqpos : 0 < z ^ 2 := sq_pos_of_pos hzpos
  have hsq : 1 / 4 ≤ z ^ 2 := by nlinarith only [hzlo]
  have hplus : |z + 1| ≤ 5 / 2 := by
    rw [abs_of_pos (by linarith only [hzlo] : 0 < z + 1)]
    linarith only [hzhi]
  have hid : |z⁻¹ ^ 2 - 1| = |z - 1| * |z + 1| / z ^ 2 := by
    rw [← abs_mul, ← abs_of_pos hsqpos, ← abs_div]
    have heq : z⁻¹ ^ 2 - 1 = -((z - 1) * (z + 1) / z ^ 2) := by
      field_simp
      ring
    rw [heq, abs_neg]
  rw [hid]
  apply (div_le_iff₀ hsqpos).2
  have hn := mul_le_mul_of_nonneg_left hplus (abs_nonneg (z - 1))
  have hd := mul_le_mul_of_nonneg_left hsq (abs_nonneg (z - 1))
  nlinarith only [hn, hd]

theorem inverse_recessiveScale_square (a : ℝ) {r : ℝ} (hr : 0 < r) :
    (recessiveScale a r)⁻¹ ^ 2 = growth (-2 * a) r := by
  have hp : (r ^ a)⁻¹ ^ 2 = r ^ (-2 * a) := by
    rw [← rpow_neg hr.le, ← rpow_two, ← rpow_mul hr.le]
    congr 1
    ring
  have he : (exp (-(r ^ 2) / 4))⁻¹ ^ 2 = exp (r ^ 2 / 2) := by
    rw [← exp_neg, pow_two, ← exp_add]
    congr 1
    ring
  dsimp only [recessiveScale, growth]
  rw [mul_inv, mul_pow, hp, he]

theorem inverse_square_scale_ratio (a v : ℝ) {r : ℝ} (hr : 0 < r) :
    v⁻¹ ^ 2 / growth (-2 * a) r = (v / recessiveScale a r)⁻¹ ^ 2 := by
  rw [← inverse_recessiveScale_square a hr]
  simp only [inv_pow, div_pow, inv_div, div_inv_eq_mul]
  ring

theorem scale_product (a : ℝ) {r : ℝ} (hr : 0 < r) :
    recessiveScale a r * growth (-2 * a - 1) r = dominantScale a r := by
  dsimp only [recessiveScale, growth, dominantScale]
  rw [mul_mul_mul_comm, ← rpow_add hr, ← exp_add]
  rw [show a + (-2 * a - 1) = -a - 1 by ring,
    show -(r ^ 2) / 4 + r ^ 2 / 2 = r ^ 2 / 4 by ring]

/-- The coefficient precedes the ray, reference, onset and basepoint. Only the
eventual threshold may depend on those later objects. -/
theorem literal_dominant_error_bound (a E : ℝ) (hE : 0 ≤ E) :
    ∀ c : ℝ, c < 0 → ∀ u : ℝ → ℝ,
      ContinuousOn u (Iic c) →
      (∀ x ∈ Iic c, 0 < u x) →
      (∀ᶠ r : ℝ in atTop, |u (-r) / recessiveScale a r - 1| ≤ E / r ^ 2) →
      ∀ x0 : ℝ, x0 ≤ c →
      ∀ᶠ r : ℝ in atTop,
        |(u (-r) * ∫ s in x0..-r, (u s)⁻¹ ^ 2) / (-dominantScale a r) - 1| ≤
          (2 + 41 * E + 4 * |2 * a + 1|) / r ^ 2 := by
  intro c hc u huc hupos hrel x0 hx0
  have hcut : ∀ᶠ r : ℝ in atTop, 0 < r ∧ -r ≤ c ∧ E / r ^ 2 ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop (max 1 (max (2 * E) (-c)))] with r hr
    have hrone : 1 ≤ r := (le_max_left _ _).trans hr
    have hrE : 2 * E ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
    have hrc : -c ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
    have hrpos : 0 < r := zero_lt_one.trans_le hrone
    refine ⟨hrpos, by linarith only [hrc], ?_⟩
    apply (div_le_iff₀ (sq_pos_of_pos hrpos)).2
    nlinarith only [hrone, hrE]
  have hsmall : ∀ᶠ r : ℝ in atTop, |u (-r) / recessiveScale a r - 1| ≤ 1 / 2 := by
    filter_upwards [hcut, hrel] with r hr he
    exact he.trans hr.2.2
  let f : ℝ → ℝ := fun s => (u (min s c))⁻¹ ^ 2
  have hret : Continuous (fun s => u (min s c)) :=
    huc.comp_continuous (continuous_id.min continuous_const) (fun s => min_le_right s c)
  have hfc : Continuous f :=
    (hret.inv₀ (fun s => (hupos _ (min_le_right s c)).ne')).pow 2
  have hfg : LocallyIntegrableOn (fun r => f (-r)) (Ioi 0) :=
    (hfc.comp continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hferr : ∀ᶠ r : ℝ in atTop, |f (-r) / growth (-2 * a) r - 1| ≤ (10 * E) / r ^ 2 := by
    filter_upwards [hcut, hrel, hsmall] with r hr he hs
    have hid : f (-r) = (u (-r))⁻¹ ^ 2 := by
      dsimp only [f]
      rw [min_eq_left hr.2.1]
    rw [hid, inverse_square_scale_ratio a (u (-r)) hr.1]
    exact (inverse_square_relative_bound hs).trans (by
      convert mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 10) using 1
      ring)
  have hcoef : 1 + 2 * (10 * E + |-2 * a - 1|) = 1 + 20 * E + 2 * |2 * a + 1| := by
    rw [show -2 * a - 1 = -(2 * a + 1) by ring, abs_neg]
    ring
  have hI := reflected_endpoint_relative_bound_explicit (-2 * a) (10 * E)
    (by positivity) f hfg hferr (-x0) (neg_pos.mpr (hx0.trans_lt hc))
  simp only [neg_neg, hcoef] at hI
  filter_upwards [hcut, hrel, hsmall, hI] with r hr he hs hi
  have hint : (∫ s in x0..-r, f s) = ∫ s in x0..-r, (u s)⁻¹ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro s hsr
    change (u (min s c))⁻¹ ^ 2 = (u s)⁻¹ ^ 2
    rw [min_eq_left (hsr.2.trans (max_le hx0 hr.2.1))]
  rw [hint] at hi
  have hprod := scale_product a hr.1
  have hm := recessiveScale_pos a hr.1
  have hg := growth_pos (-2 * a - 1) hr.1
  have hid : (u (-r) * ∫ s in x0..-r, (u s)⁻¹ ^ 2) / (-dominantScale a r) =
      (u (-r) / recessiveScale a r) *
        ((∫ s in x0..-r, (u s)⁻¹ ^ 2) / (-growth (-2 * a - 1) r)) := by
    rw [← hprod]
    field_simp
  rw [hid]
  have hz : |u (-r) / recessiveScale a r| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hs).1, (abs_le.mp hs).2]
  have heq : (u (-r) / recessiveScale a r) *
      ((∫ s in x0..-r, (u s)⁻¹ ^ 2) / (-growth (-2 * a - 1) r)) - 1 =
      (u (-r) / recessiveScale a r) *
        (((∫ s in x0..-r, (u s)⁻¹ ^ 2) / (-growth (-2 * a - 1) r)) - 1) +
        (u (-r) / recessiveScale a r - 1) := by ring
  rw [heq]
  calc
    _ ≤ |u (-r) / recessiveScale a r| *
        |((∫ s in x0..-r, (u s)⁻¹ ^ 2) / (-growth (-2 * a - 1) r)) - 1| +
        |u (-r) / recessiveScale a r - 1| := by
      simpa only [abs_mul] using abs_add_le
        ((u (-r) / recessiveScale a r) *
          (((∫ s in x0..-r, (u s)⁻¹ ^ 2) / (-growth (-2 * a - 1) r)) - 1))
        (u (-r) / recessiveScale a r - 1)
    _ ≤ 2 * ((1 + 20 * E + 2 * |2 * a + 1|) / r ^ 2) + E / r ^ 2 :=
      add_le_add (mul_le_mul hz hi (abs_nonneg _) (by norm_num)) he
    _ = (2 + 41 * E + 4 * |2 * a + 1|) / r ^ 2 := by ring

end GiantVortex.PrivateGaussianLiteralDominant

end
