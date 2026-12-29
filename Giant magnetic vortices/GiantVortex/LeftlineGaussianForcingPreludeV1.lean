module

public import GiantVortex.PrivateGaussianMomentsBounds
public import GiantVortex.WeberActualFirstPrimitive
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual Gaussian density algebra, reflected integrability and cumulative
FTC, followed by one numerical common cutoff. Every improper primitive in
the conclusions has its actual integrability produced first. -/

public section

open Real Set Filter MeasureTheory

namespace GiantVortex.LeftlineGaussianForcingPreludeV1

open PrivateGaussianMoments

/-- Exact cancellation of the reference Gaussian square, with no suppressed
power or exponential factor. This algebra does not require a relation a(k). -/
theorem inverse_square_density_product (a k : ℝ) {x : ℝ} (hx : 0 < x) :
    (density a (k / 2) x ^ 2)⁻¹ * density (4 * a - 1) (2 * k) x =
      density (2 * a - 1) k x := by
  have hp : x ^ a * x ^ a * x ^ (2 * a - 1) = x ^ (4 * a - 1) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have he : exp (-(k / 2) * x ^ 2) * exp (-(k / 2) * x ^ 2) * exp (-k * x ^ 2) =
      exp (-(2 * k) * x ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hmul : density a (k / 2) x ^ 2 * density (2 * a - 1) k x =
      density (4 * a - 1) (2 * k) x := by
    dsimp only [density]
    calc
      (x ^ a * exp (-(k / 2) * x ^ 2)) ^ 2 * (x ^ (2 * a - 1) * exp (-k * x ^ 2)) =
          (x ^ a * x ^ a * x ^ (2 * a - 1)) *
            (exp (-(k / 2) * x ^ 2) * exp (-(k / 2) * x ^ 2) * exp (-k * x ^ 2)) := by ring
      _ = _ := by rw [hp, he]
  have hn : density a (k / 2) x ^ 2 ≠ 0 := pow_ne_zero 2 (density_pos _ _ hx).ne'
  rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- A true reflected Gaussian envelope produces actual forcing L1, its actual
cumulative tail bound, and its actual closed-ray FTC jet. Only the density
is reflected, after its actual positive-ray L1 is supplied. -/
theorem reflected_gaussian_primitive {r b Y F : ℝ} (hb : 0 < b)
    (hY : 0 < Y) (_hF : 0 ≤ F) (g : ℝ → ℝ)
    (hc : ContinuousOn g (Iic (-Y)))
    (hbound : ∀ t ∈ Iic (-Y), |g t| ≤ F * density r b (-t)) :
    IntegrableOn g (Iic (-Y)) ∧
      ∀ y ∈ Iic (-Y),
        |∫ t : ℝ in Iic y, g t| ≤ F * zeroth r b (-y) ∧
        HasDerivWithinAt (fun x : ℝ => ∫ t : ℝ in Iic x, g t) (g y) (Iic (-Y)) y := by
  have hρraw := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
    (Homeomorph.neg ℝ).measurableEmbedding).2 (density_integrableOn r hb hY)
  have hset : (fun t : ℝ => -t) ⁻¹' Ici Y = Iic (-Y) := by
    ext t
    change Y ≤ -t ↔ t ≤ -Y
    constructor <;> intro ht <;> linarith only [ht]
  rw [hset] at hρraw
  have hρ : IntegrableOn (fun t : ℝ => density r b (-t)) (Iic (-Y)) := by
    simpa only [Function.comp_def] using hρraw
  have hg : IntegrableOn g (Iic (-Y)) := by
    apply (hρ.const_mul F).mono' (hc.aestronglyMeasurable measurableSet_Iic)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simpa only [Real.norm_eq_abs] using hbound t ht
  let R : ℝ → Iic (-Y) := fun t => ⟨min t (-Y), mem_Iic.mpr (min_le_right t (-Y))⟩
  let G : ℝ → ℝ := fun t => g (min t (-Y))
  have hR : Continuous R := (continuous_id.min continuous_const).subtype_mk _
  have hG : Continuous G := by
    apply (hc.domRestrict.comp hR).congr
    intro t
    rfl
  have hiG : IntegrableOn G (Iic (-Y)) := by
    apply hg.congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp only [G, min_eq_left ht]
  refine ⟨hg, ?_⟩
  intro y hy
  constructor
  · have hgy := hg.mono_set (Iic_subset_Iic.mpr hy)
    have hmajor := (hρ.mono_set (Iic_subset_Iic.mpr hy)).const_mul F
    have hbnd : ∀ᵐ t ∂volume.restrict (Iic y), ‖g t‖ ≤ F * density r b (-t) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      simpa only [Real.norm_eq_abs] using hbound t (ht.trans hy)
    have hi := (norm_integral_le_integral_norm (μ := volume.restrict (Iic y)) g).trans
      (integral_mono_ae hgy.norm hmajor hbnd)
    have heq : (∫ t : ℝ in Iic y, density r b (-t)) = zeroth r b (-y) := by
      rw [integral_comp_neg_Iic, ← integral_Ici_eq_integral_Ioi]
      rfl
    simpa only [Real.norm_eq_abs, integral_const_mul, heq] using hi
  · have hd := WeberActualModelKernel.cumulative_hasDerivWithinAt hiG hG hy
    have hGy : G y = g y := by simp only [G, min_eq_left hy]
    rw [hGy] at hd
    apply hd.congr_of_mem ?_ hy
    intro x hx
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    simp only [G, min_eq_left (ht.trans hx)]

/-- One numerical cutoff supplies BOTH compact power-window moment cutoffs.
It is chosen before any a, k, forcing amplitude or actual function. -/
theorem exists_common_gaussian_forcing_cutoff (alo ahi klo : ℝ) (hklo : 0 < klo) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      (max |4 * alo| |4 * ahi| + 2) / (2 * klo) ≤ Y0 ^ 2 ∧
      (max |2 * alo - 1| |2 * ahi - 1| + 2) / klo ≤ Y0 ^ 2 := by
  let q1 : ℝ := (max |4 * alo| |4 * ahi| + 2) / (2 * klo)
  let q2 : ℝ := (max |2 * alo - 1| |2 * ahi - 1| + 2) / klo
  have hmax1 : 0 ≤ max |4 * alo| |4 * ahi| := (abs_nonneg _).trans (le_max_left _ _)
  have hq1 : 0 ≤ q1 := div_nonneg (by linarith only [hmax1]) (mul_nonneg (by norm_num) hklo.le)
  let Q : ℝ := max q1 q2
  have hQ : 0 ≤ Q := hq1.trans (le_max_left _ _)
  let Y0 : ℝ := 1 + Real.sqrt Q
  have hroot : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
  have hY0 : 1 ≤ Y0 := by dsimp only [Y0]; linarith only [hroot]
  have hrootY : Real.sqrt Q ≤ Y0 := by dsimp only [Y0]; linarith
  have hsq : Q ≤ Y0 ^ 2 := by
    calc
      Q = Real.sqrt Q ^ 2 := (Real.sq_sqrt hQ).symm
      _ ≤ Y0 ^ 2 := (sq_le_sq₀ hroot (zero_le_one.trans hY0)).2 hrootY
  exact ⟨Y0, hY0, (le_max_left q1 q2).trans hsq, (le_max_right q1 q2).trans hsq⟩

end GiantVortex.LeftlineGaussianForcingPreludeV1

end
