module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow

public section

open Set MeasureTheory

namespace GiantVortex.PrivateVolterraMass

theorem cumulative_mass_pow_integral
    {h : ℝ → ℝ} {c x : ℝ}
    (hc : Continuous h)
    (h0 : ∀ t ≤ c, 0 ≤ h t)
    (hi : IntegrableOn h (Iic c))
    (hx : x ≤ c) (n : ℕ) :
    IntegrableOn
      (fun t : ℝ => h t * (∫ s : ℝ in Iic t, h s) ^ n) (Iic x) ∧
    (∫ t : ℝ in Iic x, h t * (∫ s : ℝ in Iic t, h s) ^ n) =
      (∫ s : ℝ in Iic x, h s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ :=
    fun t => (∫ s : ℝ in Iic c, h s) + ∫ s : ℝ in c..t, h s
  have hFH : ∀ t ≤ c, F t = ∫ s : ℝ in Iic t, h s := by
    intro t ht
    dsimp [F]
    rw [← intervalIntegral.integral_Iic_sub_Iic hi
      (hi.mono_set (Iic_subset_Iic.mpr ht))]
    ring
  have hdF : ∀ t, HasDerivAt F (h t) t := by
    intro t
    simpa only [F] using
      (hc.integral_hasStrictDerivAt c t).hasDerivAt.const_add
        (∫ s : ℝ in Iic c, h s)
  have hFc : Continuous F :=
    continuous_iff_continuousAt.mpr fun t => (hdF t).continuousAt
  have hFb : ∀ t ≤ c, 0 ≤ F t ∧ F t ≤ ∫ s : ℝ in Iic c, h s := by
    intro t ht
    rw [hFH t ht]
    constructor
    · apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      exact h0 s (hs.trans ht)
    · apply setIntegral_mono_set hi
      · filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
        exact h0 s hs
      · exact (Iic_subset_Iic.mpr ht).eventuallySubset
  have hgi : IntegrableOn (fun t => h t * F t ^ n) (Iic x) := by
    refine ((hi.mono_set (Iic_subset_Iic.mpr hx)).mul_const
      ((∫ s : ℝ in Iic c, h s) ^ n)).mono'
      (hc.mul (hFc.pow n)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have ht' : t ≤ c := ht.trans hx
    have hFt := hFb t ht'
    rw [Real.norm_of_nonneg (mul_nonneg (h0 t ht') (pow_nonneg hFt.1 n))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hFt.1 hFt.2 n) (h0 t ht')
  have hlim : Filter.Tendsto F Filter.atBot (nhds 0) := by
    apply (tendsto_integral_Iic_zero
      (f := h) (Filter.tendsto_id : Filter.Tendsto (id : ℝ → ℝ)
        Filter.atBot Filter.atBot)).congr'
    filter_upwards [Filter.Iic_mem_atBot c] with t ht
    exact (hFH t ht).symm
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have hdG : ∀ t, HasDerivAt
      (fun u => F u ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      (h t * F t ^ n) t := by
    intro t
    convert ((hdF t).pow (n + 1)).div_const ((n + 1 : ℕ) : ℝ) using 1
    simp only [Nat.add_sub_cancel]
    field_simp [hn]
  have hlimG : Filter.Tendsto
      (fun t => F t ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      Filter.atBot (nhds 0) := by
    simpa using (hlim.pow (n + 1)).div_const ((n + 1 : ℕ) : ℝ)
  have heq :
      (fun t => h t * F t ^ n) =ᵐ[volume.restrict (Iic x)]
        (fun t => h t * (∫ s : ℝ in Iic t, h s) ^ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [hFH t (ht.trans hx)]
  refine ⟨hgi.congr heq, ?_⟩
  calc
    (∫ t : ℝ in Iic x, h t * (∫ s : ℝ in Iic t, h s) ^ n) =
        ∫ t : ℝ in Iic x, h t * F t ^ n :=
      (integral_congr_ae heq).symm
    _ = F x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      simpa only [sub_zero] using
        integral_Iic_of_hasDerivAt_of_tendsto'
          (fun t _ => hdG t) hgi hlimG
    _ = (∫ s : ℝ in Iic x, h s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      rw [hFH x hx]

end GiantVortex.PrivateVolterraMass

end
