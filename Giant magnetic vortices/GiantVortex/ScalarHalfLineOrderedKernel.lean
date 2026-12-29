module

public import GiantVortex.ScalarGaussianKernelBounds
import Mathlib.Tactic.Positivity

/-! Uniform bounds for the two ordered tail kernels, including the physical
derivative coordinate of the scalar Green response. -/

public section
open Set
namespace GiantVortex.ScalarReductionOfOrder

theorem halfLine_ordered_kernel_bounds {d dp : ℝ → ℝ} {K c B : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hB : 0 ≤ B)
    (hd : ContinuousOn d (Ici K)) (hpos : ∀ s ∈ Ici K, 0 < d s)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici K, x ≤ s →
      d s/d x ≤ Real.exp (-c*(s^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x)
    {x s : ℝ} (hx : K ≤ x) (hxs : x ≤ s) :
    |companion d K x*d s| ≤ 1/c+(B/c+1) ∧
      |companionJet d dp K x*d s| ≤ 1/c+(B/c+1) := by
  have hs : K ≤ s := hx.trans hxs
  have hx0 : 0 ≤ x := (zero_le_one.trans hK).trans hx
  have hbase : 0 < 1+x := by linarith only [hx0]
  have hrat : ∀ u ∈ Icc K s, ∀ v ∈ Icc K s, u ≤ v →
      d v/d u ≤ 1*Real.exp (-c*(v^2-u^2)) := by
    intro u hu v hv huv
    simpa only [one_mul] using hratio u hu.1 v hv.1 huv
  have he : Real.exp (-c*(s^2-x^2)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (sub_nonneg.mpr (pow_le_pow_left₀ hx0 hxs 2)))
  have hv := companion_gaussian_bound hK hc (hd.mono Icc_subset_Ici_self)
    (fun u hu => hpos u hu.1) hrat ⟨hx,hxs⟩ ⟨hs,le_rfl⟩ hxs
  have hj := companionJet_gaussian_bound hK hc hB (hd.mono Icc_subset_Ici_self)
    (fun u hu => hpos u hu.1) hrat ⟨hx,hxs⟩ ⟨hs,le_rfl⟩ hxs (hjet x hx)
  simp only [one_pow,mul_one] at hv hj
  have hden : 1/(c*(1+x)) ≤ 1/c := one_div_le_one_div_of_le hc
    (by nlinarith only [mul_nonneg hc.le hx0])
  have hv' : |companion d K x*d s| ≤ 1/c := by
    rw [abs_of_nonneg (mul_nonneg (companion_nonneg hx (hpos x hx).le) (hpos s hs).le)]
    exact hv.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans
      (by simpa only [mul_one] using hden))
  have hj' : |companionJet d dp K x*d s| ≤ B/c+1 := by
    rw [abs_mul,abs_of_pos (hpos s hs)]
    rw [div_mul_eq_mul_div] at hj
    exact ((div_le_div_iff_of_pos_right hbase).mp hj).trans
      (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left he
            (show 0 ≤ B/c+1 by positivity)))
  exact ⟨hv'.trans (le_add_of_nonneg_right (by positivity)),
    hj'.trans (le_add_of_nonneg_left (by positivity))⟩

theorem frame_le_left_of_gaussian_ratio {d : ℝ → ℝ} {K c : ℝ}
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hpos : ∀ s ∈ Ici K, 0 < d s)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici K, x ≤ s →
      d s/d x ≤ Real.exp (-c*(s^2-x^2))) {s : ℝ} (hs : K ≤ s) :
    |d s| ≤ d K := by
  have he : Real.exp (-c*(s^2-K^2)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
      (sub_nonneg.mpr (pow_le_pow_left₀ hK hs 2)))
  have hb := (div_le_iff₀ (hpos K le_rfl)).mp
    ((hratio K le_rfl s hs hs).trans he)
  simpa only [one_mul,abs_of_pos (hpos s hs)] using hb

end GiantVortex.ScalarReductionOfOrder
end
