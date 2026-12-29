module

public import GiantVortex.PrivateGaussianMomentsBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative zeroth and first Gaussian moments with elementary cutoffs. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PrivateGaussianMoments

theorem density_tendsto_zero (r : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (density r b) atTop (𝓝 0) := by
  have he : Tendsto (fun s : ℝ => exp (-(1 / 2) * s)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
  exact (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb r).trans_tendsto he

theorem density_hasDerivAt (r b : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (density r b)
      (r * density (r - 1) b s - 2 * b * density (r + 1) b s) s := by
  have hder := (hasDerivAt_rpow_const (Or.inl hs.ne') :
    HasDerivAt (fun x : ℝ => x ^ r) (r * s ^ (r - 1)) s).mul
    ((((hasDerivAt_id s).pow 2).const_mul (-b)).exp)
  convert hder using 1
  · funext x
    simp only [density, Pi.mul_apply, Pi.pow_apply, id_eq]
  · rw [density_shift r b hs]
    dsimp only [density]
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring

theorem density_sub_two (r b : ℝ) {s : ℝ} (hs : 0 < s) :
    density (r - 2) b s = density r b s / s ^ 2 := by
  dsimp only [density]
  rw [rpow_sub hs, rpow_two]
  ring

theorem flux_integral (r : ℝ) {b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) :
    (∫ s in Ici Y, 2 * b * density r b s - (r - 1) * density (r - 2) b s) =
      density (r - 1) b Y := by
  have hint := ((density_integrableOn r hb hY).const_mul (2 * b)).sub
    ((density_integrableOn (r - 2) hb hY).const_mul (r - 1))
  have hder : ∀ s ∈ Ici Y, HasDerivAt (density (r - 1) b)
      (-(2 * b * density r b s - (r - 1) * density (r - 2) b s)) s := by
    intro s hs
    have hd := density_hasDerivAt (r - 1) b (hY.trans_le hs)
    simp only [show r - 1 - 1 = r - 2 by ring, show r - 1 + 1 = r by ring] at hd
    convert hd using 1; ring
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hder
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp hint.neg) (density_tendsto_zero (r - 1) hb)
  rw [integral_neg, zero_sub] at hFTC
  rw [integral_Ici_eq_integral_Ioi]
  linarith only [hFTC]

theorem flux_comparison (r : ℝ) {b l u Y s : ℝ}
    (hl : 0 < l) (hlb : l ≤ b) (hbu : b ≤ u) (hY : 0 < Y)
    (hcut : |r - 1| ≤ l * Y ^ 2) (hs : Y ≤ s) :
    l * density r b s ≤ 2 * b * density r b s - (r - 1) * density (r - 2) b s ∧
      2 * b * density r b s - (r - 1) * density (r - 2) b s ≤ 3 * u * density r b s := by
  have hspos : 0 < s := hY.trans_le hs
  have hsq : 0 < s ^ 2 := sq_pos_of_pos hspos
  have habs : |r - 1| ≤ l * s ^ 2 := hcut.trans
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hY.le hspos.le).2 hs) hl.le)
  have hlow : -l ≤ (r - 1) / s ^ 2 := (le_div_iff₀ hsq).2 (by
    linarith only [(abs_le.mp habs).1])
  have hupp : (r - 1) / s ^ 2 ≤ l := (div_le_iff₀ hsq).2 (abs_le.mp habs).2
  have hcoeff : l ≤ 2 * b - (r - 1) / s ^ 2 ∧
      2 * b - (r - 1) / s ^ 2 ≤ 3 * u := by
    constructor <;> linarith only [hlb, hbu, hlow, hupp]
  have heq : 2 * b * density r b s - (r - 1) * density (r - 2) b s =
      (2 * b - (r - 1) / s ^ 2) * density r b s := by
    rw [density_sub_two r b hspos]
    ring
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right hcoeff.1 (density_pos r b hspos).le,
    mul_le_mul_of_nonneg_right hcoeff.2 (density_pos r b hspos).le⟩

theorem zeroth_bounds_of_cutoff (r : ℝ) {b l u Y : ℝ}
    (hl : 0 < l) (hlb : l ≤ b) (hbu : b ≤ u) (hY : 0 < Y)
    (hcut : |r - 1| ≤ l * Y ^ 2) :
    density (r - 1) b Y / (3 * u) ≤ zeroth r b Y ∧
      zeroth r b Y ≤ density (r - 1) b Y / l := by
  have hb : 0 < b := hl.trans_le hlb
  have hu : 0 < u := hb.trans_le hbu
  have hint := density_integrableOn r hb hY
  have hg := (hint.const_mul (2 * b)).sub
    ((density_integrableOn (r - 2) hb hY).const_mul (r - 1))
  have hlo := integral_mono_ae (hint.const_mul l) hg (by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact (flux_comparison r hl hlb hbu hY hcut hs).1)
  have hhi := integral_mono_ae hg (hint.const_mul (3 * u)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact (flux_comparison r hl hlb hbu hY hcut hs).2)
  change (∫ s in Ici Y, l * density r b s) ≤ _ at hlo
  change _ ≤ ∫ s in Ici Y, (3 * u) * density r b s at hhi
  rw [integral_const_mul] at hlo hhi
  simp only [Pi.sub_apply] at hlo hhi
  rw [flux_integral r hb hY] at hlo hhi
  change l * zeroth r b Y ≤ density (r - 1) b Y at hlo
  change density (r - 1) b Y ≤ (3 * u) * zeroth r b Y at hhi
  constructor
  · exact (div_le_iff₀ (mul_pos (by norm_num) hu)).2 (by linarith only [hhi])
  · exact (le_div_iff₀ hl).2 (by linarith only [hlo])

theorem zeroth_integrableOn (r : ℝ) {b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) :
    IntegrableOn (zeroth r b) (Ici Y) := by
  have hder : ∀ s ∈ Ici Y, HasDerivAt (first r b) (-zeroth r b s) s :=
    fun s hs => first_hasDerivAt r hb (hY.trans_le hs)
  have hnonpos : ∀ s ∈ Ioi Y, -zeroth r b s ≤ 0 := by
    intro s hs
    exact neg_nonpos.mpr (zeroth_pos r hb (hY.trans hs)).le
  have hint := integrableOn_Ioi_deriv_of_nonpos' hder hnonpos (first_tendsto_zero r hb)
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  convert hint.neg using 1
  funext s
  exact (neg_neg (zeroth r b s)).symm

theorem first_eq_integral_zeroth (r : ℝ) {b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) :
    first r b Y = ∫ s in Ici Y, zeroth r b s := by
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s hs => first_hasDerivAt r hb (hY.trans_le hs))
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp (zeroth_integrableOn r hb hY).neg)
    (first_tendsto_zero r hb)
  rw [integral_neg, zero_sub] at hFTC
  rw [integral_Ici_eq_integral_Ioi]
  linarith only [hFTC]

theorem first_bounds_of_cutoff (r : ℝ) {b l u Y : ℝ}
    (hl : 0 < l) (hlb : l ≤ b) (hbu : b ≤ u) (hY : 0 < Y)
    (hcut : |r - 1| ≤ l * Y ^ 2) (hcut' : |r - 2| ≤ l * Y ^ 2) :
    density (r - 2) b Y / (9 * u ^ 2) ≤ first r b Y ∧
      first r b Y ≤ density (r - 2) b Y / l ^ 2 := by
  have hb : 0 < b := hl.trans_le hlb
  have hu : 0 < u := hb.trans_le hbu
  have hint := zeroth_integrableOn r hb hY
  have hbase := density_integrableOn (r - 1) hb hY
  have hbounds (s : ℝ) (hs : s ∈ Ici Y) := zeroth_bounds_of_cutoff r hl hlb hbu
    (hY.trans_le hs) (hcut.trans
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hY.le (hY.trans_le hs).le).2 hs) hl.le))
  have hlo := integral_mono_ae (hbase.div_const (3 * u)) hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact (hbounds s hs).1)
  have hhi := integral_mono_ae hint (hbase.div_const l) (by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact (hbounds s hs).2)
  change (∫ s in Ici Y, density (r - 1) b s / (3 * u)) ≤ _ at hlo
  change _ ≤ ∫ s in Ici Y, density (r - 1) b s / l at hhi
  rw [integral_div, ← first_eq_integral_zeroth r hb hY] at hlo hhi
  change zeroth (r - 1) b Y / (3 * u) ≤ first r b Y at hlo
  change first r b Y ≤ zeroth (r - 1) b Y / l at hhi
  have hshift := zeroth_bounds_of_cutoff (r - 1) hl hlb hbu hY (by
    simpa only [show r - 1 - 1 = r - 2 by ring] using hcut')
  simp only [show r - 1 - 1 = r - 2 by ring] at hshift
  constructor
  · calc
      density (r - 2) b Y / (9 * u ^ 2) =
          (density (r - 2) b Y / (3 * u)) / (3 * u) := by rw [div_div]; congr 1; ring
      _ ≤ zeroth (r - 1) b Y / (3 * u) :=
        div_le_div_of_nonneg_right hshift.1 (mul_pos (by norm_num) hu).le
      _ ≤ first r b Y := hlo
  · calc
      first r b Y ≤ zeroth (r - 1) b Y / l := hhi
      _ ≤ (density (r - 2) b Y / l) / l := div_le_div_of_nonneg_right hshift.2 hl.le
      _ = density (r - 2) b Y / l ^ 2 := by rw [div_div, pow_two]

theorem uniform_moment_bounds (rlo rhi blo bhi Y0 : ℝ)
    (hblo : 0 < blo) (hY0 : 1 ≤ Y0)
    (hcut : (max |rlo| |rhi| + 2) / blo ≤ Y0 ^ 2) :
    ∀ r ∈ Icc rlo rhi, ∀ b ∈ Icc blo bhi, ∀ Y, Y0 ≤ Y →
      (density (r - 1) b Y / (3 * bhi) ≤ zeroth r b Y ∧
        zeroth r b Y ≤ density (r - 1) b Y / blo) ∧
      (density (r - 2) b Y / (9 * bhi ^ 2) ≤ first r b Y ∧
        first r b Y ≤ density (r - 2) b Y / blo ^ 2) := by
  intro r hr b hb Y hY
  have hY0pos : 0 < Y0 := lt_of_lt_of_le (by norm_num) hY0
  have hYpos : 0 < Y := hY0pos.trans_le hY
  have hrabs : |r| ≤ max |rlo| |rhi| := by
    apply abs_le.mpr
    constructor
    · have := le_max_left |rlo| |rhi|
      linarith only [hr.1, neg_abs_le rlo, this]
    · have := le_max_right |rlo| |rhi|
      linarith only [hr.2, le_abs_self rhi, this]
  have hpower : max |rlo| |rhi| + 2 ≤ blo * Y ^ 2 := by
    have h0 := (div_le_iff₀ hblo).1 hcut
    have h0' : max |rlo| |rhi| + 2 ≤ blo * Y0 ^ 2 := by
      simpa only [mul_comm] using h0
    exact h0'.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hY0pos.le hYpos.le).2 hY) hblo.le)
  have hcut1 : |r - 1| ≤ blo * Y ^ 2 := by
    have ha := abs_sub r 1
    norm_num only [abs_one] at ha
    linarith only [ha, hrabs, hpower]
  have hcut2 : |r - 2| ≤ blo * Y ^ 2 := by
    have ha := abs_sub r 2
    norm_num at ha
    linarith only [ha, hrabs, hpower]
  exact ⟨zeroth_bounds_of_cutoff r hblo hb.1 hb.2 hYpos hcut1,
    first_bounds_of_cutoff r hblo hb.1 hb.2 hYpos hcut1 hcut2⟩

end GiantVortex.PrivateGaussianMoments

end
