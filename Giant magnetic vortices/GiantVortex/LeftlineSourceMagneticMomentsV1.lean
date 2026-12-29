module

public import GiantVortex.PrivateGaussianMomentsBounds
public import GiantVortex.LeftlineGreenCompanionPrivateV1
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Actual L1 precedes every Green integral comparison. The power and rate
window has a common cutoff chosen before the individual coefficient and
coordinate; no moment or weighted-membership hypothesis is introduced. -/

public section

open Set Real MeasureTheory

namespace GiantVortex.LeftlineSourceMagneticMomentsV1

open PrivateGaussianMoments

private theorem negative_density_integrable {k Y : ℝ}
    (hk : 0 < k) (hY : 0 < Y) (r : ℝ) :
    IntegrableOn (fun t : ℝ => density r k (-t)) (Iic (-Y)) := by
  have hraw := (MeasurePreserving.integrableOn_comp_preimage
    (Measure.measurePreserving_neg _) (Homeomorph.neg ℝ).measurableEmbedding).2
      (density_integrableOn r hk hY)
  have hset : (fun t : ℝ => -t) ⁻¹' Ici Y = Iic (-Y) := by
    ext t
    change Y ≤ -t ↔ t ≤ -Y
    constructor <;> intro ht <;> linarith only [ht]
  rw [hset] at hraw
  simpa only [Function.comp_def] using hraw

/-- A true continuous Gaussian coefficient envelope produces its actual
zeroth and first absolute moments. Positivity comes from the lower bound. -/
theorem magnetic_gaussian_actual_moments {k Y L U : ℝ}
    (hk : 0 < k) (hY : 0 < Y) (hL : 0 < L) (_hU : 0 ≤ U)
    (h : ℝ → ℝ) (hc : ContinuousOn h (Iic (-Y)))
    (hbound : ∀ t ∈ Iic (-Y), L * density k k (-t) ≤ h t ∧
      h t ≤ U * density k k (-t)) :
    (∀ t ∈ Iic (-Y), 0 < h t) ∧ IntegrableOn h (Iic (-Y)) ∧
      IntegrableOn (fun t : ℝ => t * h t) (Iic (-Y)) := by
  have hpos : ∀ t ∈ Iic (-Y), 0 < h t := by
    intro t ht
    have htY : t ≤ -Y := ht
    have ht0 : 0 < -t := by linarith only [htY, hY]
    exact (mul_pos hL (density_pos k k ht0)).trans_le (hbound t ht).1
  have hρ := negative_density_integrable hk hY k
  have hρ1 := negative_density_integrable hk hY (k + 1)
  have hh : IntegrableOn h (Iic (-Y)) := by
    apply (hρ.const_mul U).mono' (hc.aestronglyMeasurable measurableSet_Iic)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simpa only [Real.norm_eq_abs, abs_of_pos (hpos t ht)] using (hbound t ht).2
  have hcth : ContinuousOn (fun t : ℝ => t * h t) (Iic (-Y)) := by
    apply (continuousOn_id.mul hc).congr
    intro t ht
    simp only [Pi.mul_apply, id_eq]
  have hth : IntegrableOn (fun t : ℝ => t * h t) (Iic (-Y)) := by
    apply (hρ1.const_mul U).mono' (hcth.aestronglyMeasurable measurableSet_Iic)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have htY : t ≤ -Y := ht
    have ht0 : t < 0 := by linarith only [htY, hY]
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg ht0, abs_of_pos (hpos t ht),
      density_shift k k (neg_pos.mpr ht0)]
    nlinarith only [mul_le_mul_of_nonneg_left (hbound t ht).2 (neg_pos.mpr ht0).le]
  exact ⟨hpos, hh, hth⟩

private theorem negative_density_integral (k y : ℝ) :
    (∫ t : ℝ in Iic y, density k k (-t)) = zeroth k k (-y) := by
  rw [integral_comp_neg_Iic, ← integral_Ici_eq_integral_Ioi]
  rfl

private theorem negative_density_green_integral (k y : ℝ) :
    (∫ t : ℝ in Iic y, (y - t) * density k k (-t)) = first k k (-y) := by
  have heq : (fun t : ℝ => (y - t) * density k k (-t)) =
      (fun t : ℝ => ((-t) - (-y)) * density k k (-t)) := by
    funext t
    congr 1
    ring
  rw [heq]
  rw [integral_comp_neg_Iic y (fun s : ℝ => (s - (-y)) * density k k s),
    ← integral_Ici_eq_integral_Ioi]
  rfl

/-- One cutoff before all k and Y supplies positive actual Green weights and
their common Gaussian comparisons. The actual h and t*h L1 statements are
produced before every integral comparison; these are literal Green kernels. -/
theorem exists_uniform_green_gaussian_comparisons
    (klo khi R : ℝ) (hklo : 0 < klo) :
    ∃ Y0 : ℝ, R ≤ Y0 ∧ 1 ≤ Y0 ∧
      ∀ k ∈ Icc klo khi, ∀ Y : ℝ, Y0 ≤ Y →
      ∀ L U : ℝ, 0 < L → 0 ≤ U → ∀ h : ℝ → ℝ,
      ContinuousOn h (Iic (-Y)) →
      (∀ t ∈ Iic (-Y), L * density k k (-t) ≤ h t ∧ h t ≤ U * density k k (-t)) →
      IntegrableOn h (Iic (-Y)) ∧ IntegrableOn (fun t : ℝ => t * h t) (Iic (-Y)) ∧
      ∀ y ∈ Iic (-Y),
        0 < (∫ t : ℝ in Iic y, h t) ∧
        0 < (∫ t : ℝ in Iic y, (y - t) * h t) ∧
        (L / (3 * khi)) * density (k - 1) k (-y) ≤ (∫ t : ℝ in Iic y, h t) ∧
        (∫ t : ℝ in Iic y, h t) ≤ (U / klo) * density (k - 1) k (-y) ∧
        (L / (9 * khi ^ 2)) * density (k - 2) k (-y) ≤
          (∫ t : ℝ in Iic y, (y - t) * h t) ∧
        (∫ t : ℝ in Iic y, (y - t) * h t) ≤ (U / klo ^ 2) * density (k - 2) k (-y) := by
  let q : ℝ := (max |klo| |khi| + 2) / klo
  let Y0 : ℝ := max R (1 + Real.sqrt q)
  have hY01 : 1 ≤ Y0 :=
    (by linarith only [Real.sqrt_nonneg q] : 1 ≤ 1 + Real.sqrt q).trans (le_max_right _ _)
  have hq : 0 ≤ q := div_nonneg
    (by have := (abs_nonneg klo).trans (le_max_left |klo| |khi|); linarith)
    hklo.le
  have hsqrtY : Real.sqrt q ≤ Y0 :=
    (by linarith only [Real.sqrt_nonneg q] : Real.sqrt q ≤ 1 + Real.sqrt q).trans (le_max_right _ _)
  have hcut : (max |klo| |khi| + 2) / klo ≤ Y0 ^ 2 := by
    change q ≤ Y0 ^ 2
    calc
      q = Real.sqrt q ^ 2 := (Real.sq_sqrt hq).symm
      _ ≤ Y0 ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (zero_le_one.trans hY01)).2 hsqrtY
  refine ⟨Y0, le_max_left _ _, hY01, ?_⟩
  intro k hk Y hY L U hL hU h hc hbound
  have hkpos : 0 < k := hklo.trans_le hk.1
  have hYpos : 0 < Y := (zero_lt_one.trans_le hY01).trans_le hY
  have hactual := magnetic_gaussian_actual_moments hkpos hYpos hL hU h hc hbound
  have hρ := negative_density_integrable hkpos hYpos k
  have hρ1 := negative_density_integrable hkpos hYpos (k + 1)
  have htρ : IntegrableOn (fun t : ℝ => t * density k k (-t)) (Iic (-Y)) := by
    apply hρ1.neg.congr_fun
    · intro t ht
      have htY : t ≤ -Y := ht
      have ht0 : 0 < -t := by linarith only [htY, hYpos]
      change -density (k + 1) k (-t) = t * density k k (-t)
      rw [density_shift k k ht0]
      ring
    · exact measurableSet_Iic
  refine ⟨hactual.2.1, hactual.2.2, ?_⟩
  intro y hy
  have hyY : y ≤ -Y := hy
  have hyy : Y0 ≤ -y := by linarith only [hyY, hY]
  have hm := uniform_moment_bounds klo khi klo khi Y0 hklo hY01 hcut k hk k hk (-y) hyy
  have hhy := hactual.2.1.mono_set (Iic_subset_Iic.mpr hy)
  have hρy := hρ.mono_set (Iic_subset_Iic.mpr hy)
  have hgy := LeftlineMagneticGreenCompanion.green_kernel_integrableOn hactual.2.1 hactual.2.2 hy
  have hργ := LeftlineMagneticGreenCompanion.green_kernel_integrableOn hρ htρ hy
  have hcumlo : L * zeroth k k (-y) ≤ (∫ t : ℝ in Iic y, h t) := by
    rw [← negative_density_integral, ← integral_const_mul]
    apply setIntegral_mono_on (hρy.const_mul L) hhy measurableSet_Iic
    intro t ht
    exact (hbound t (ht.trans hy)).1
  have hcumhi : (∫ t : ℝ in Iic y, h t) ≤ U * zeroth k k (-y) := by
    rw [← negative_density_integral, ← integral_const_mul]
    apply setIntegral_mono_on hhy (hρy.const_mul U) measurableSet_Iic
    intro t ht
    exact (hbound t (ht.trans hy)).2
  have hgreenlo : L * first k k (-y) ≤ (∫ t : ℝ in Iic y, (y - t) * h t) := by
    rw [← negative_density_green_integral, ← integral_const_mul]
    apply setIntegral_mono_on (hργ.const_mul L) hgy measurableSet_Iic
    intro t ht
    have hp := mul_le_mul_of_nonneg_left (hbound t (ht.trans hy)).1 (sub_nonneg.mpr ht)
    nlinarith only [hp]
  have hgreenhi : (∫ t : ℝ in Iic y, (y - t) * h t) ≤ U * first k k (-y) := by
    rw [← negative_density_green_integral, ← integral_const_mul]
    apply setIntegral_mono_on hgy (hργ.const_mul U) measurableSet_Iic
    intro t ht
    have hp := mul_le_mul_of_nonneg_left (hbound t (ht.trans hy)).2 (sub_nonneg.mpr ht)
    nlinarith only [hp]
  have hypos : 0 < -y := hYpos.trans_le (by linarith only [hyY])
  refine ⟨(mul_pos hL (zeroth_pos k hkpos hypos)).trans_le hcumlo,
    (mul_pos hL (first_pos k hkpos hypos)).trans_le hgreenlo, ?_, ?_, ?_, ?_⟩
  · calc
      (L / (3 * khi)) * density (k - 1) k (-y) =
          L * (density (k - 1) k (-y) / (3 * khi)) := by ring
      _ ≤ L * zeroth k k (-y) := mul_le_mul_of_nonneg_left hm.1.1 hL.le
      _ ≤ _ := hcumlo
  · calc
      (∫ t : ℝ in Iic y, h t) ≤ U * zeroth k k (-y) := hcumhi
      _ ≤ U * (density (k - 1) k (-y) / klo) := mul_le_mul_of_nonneg_left hm.1.2 hU
      _ = _ := by ring
  · calc
      (L / (9 * khi ^ 2)) * density (k - 2) k (-y) =
          L * (density (k - 2) k (-y) / (9 * khi ^ 2)) := by ring
      _ ≤ L * first k k (-y) := mul_le_mul_of_nonneg_left hm.2.1 hL.le
      _ ≤ _ := hgreenlo
  · calc
      (∫ t : ℝ in Iic y, (y - t) * h t) ≤ U * first k k (-y) := hgreenhi
      _ ≤ U * (density (k - 2) k (-y) / klo ^ 2) := mul_le_mul_of_nonneg_left hm.2.2 hU
      _ = _ := by ring

private theorem density_product (r s b d : ℝ) {x : ℝ} (hx : 0 < x) :
    density r b x * density s d x = density (r + s) (b + d) x := by
  dsimp only [density]
  rw [Real.rpow_add hx]
  have he : Real.exp (-b * x ^ 2) * Real.exp (-d * x ^ 2) =
      Real.exp (-(b + d) * x ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (x ^ r * Real.exp (-b * x ^ 2)) * (x ^ s * Real.exp (-d * x ^ 2)) =
        (x ^ r * x ^ s) * (Real.exp (-b * x ^ 2) * Real.exp (-d * x ^ 2)) := by ring
    _ = _ := by rw [he]

/-- An algebraic consumer of the produced h0/r and Green-weight bounds.
The actual coefficient c is2ΓΦ while h0 is4ΓΦD3. No weighted membership,
outer integrability or normalized-derivative estimate is an input. -/
theorem source_coupling_gaussian_bounds
    {k x Γ φ D3 p Uh Cr Cp : ℝ} (hx : 0 < x)
    (hUh : 0 ≤ Uh) (hCr : 0 ≤ Cr) (hp : 0 ≤ p)
    (hhpos : 0 < 4 * Γ * φ * D3)
    (hhupper : 4 * Γ * φ * D3 ≤ Uh * density k k x)
    (hr : 2 * φ ^ 2 ≤ (Cr / x) * (4 * Γ * φ * D3))
    (hpupper : p ≤ Cp * density (k - 2) k x) :
    |D3 * (2 * Γ * φ) * p| ≤
        (Uh * Cp / 2) * density (4 * ((k - 1) / 2)) (2 * k) x ∧
      (2 * φ ^ 2 * p) / (4 * Γ * φ * D3) ≤
        (Cr * Cp) * density (2 * ((k - 1) / 2) - 2) k x := by
  have hfirst : D3 * (2 * Γ * φ) * p = ((4 * Γ * φ * D3) * p) / 2 := by ring
  have hprod : (4 * Γ * φ * D3) * p ≤
      (Uh * density k k x) * (Cp * density (k - 2) k x) :=
    mul_le_mul hhupper hpupper hp (mul_nonneg hUh (density_pos k k hx).le)
  have hd : density k k x * density (k - 2) k x =
      density (4 * ((k - 1) / 2)) (2 * k) x := by
    rw [density_product k (k - 2) k k hx]
    congr 1 <;> ring
  constructor
  · rw [hfirst, abs_of_nonneg (div_nonneg (mul_nonneg hhpos.le hp) (by norm_num))]
    calc
      ((4 * Γ * φ * D3) * p) / 2 ≤
          ((Uh * density k k x) * (Cp * density (k - 2) k x)) / 2 :=
        div_le_div_of_nonneg_right hprod (by norm_num)
      _ = (Uh * Cp / 2) * (density k k x * density (k - 2) k x) := by ring
      _ = _ := by rw [hd]
  · have hrp : 2 * φ ^ 2 * p ≤ ((Cr / x) * (4 * Γ * φ * D3)) * p :=
      mul_le_mul_of_nonneg_right hr hp
    have hratio : (2 * φ ^ 2 * p) / (4 * Γ * φ * D3) ≤ (Cr / x) * p := by
      apply (div_le_iff₀ hhpos).2
      nlinarith only [hrp]
    have hdshift : density (k - 2) k x =
        x * density (2 * ((k - 1) / 2) - 2) k x := by
      have hs := density_shift (2 * ((k - 1) / 2) - 2) k hx
      rw [show 2 * ((k - 1) / 2) - 2 + 1 = k - 2 by ring] at hs
      exact hs
    calc
      (2 * φ ^ 2 * p) / (4 * Γ * φ * D3) ≤ (Cr / x) * p := hratio
      _ ≤ (Cr / x) * (Cp * density (k - 2) k x) :=
        mul_le_mul_of_nonneg_left hpupper (div_nonneg hCr hx.le)
      _ = (Cr * Cp) * density (2 * ((k - 1) / 2) - 2) k x := by
        rw [hdshift]
        field_simp [hx.ne']

end GiantVortex.LeftlineSourceMagneticMomentsV1

end
