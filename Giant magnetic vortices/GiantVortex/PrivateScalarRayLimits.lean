module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Ordinary closed-ray calculus. Unelaborated source text only. These
generic lemmas neither select a physical solution nor assert a source theorem. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateScalarRayLimits

theorem eq_of_hasDerivWithinAt_zero_Iic {c : ℝ} (f : ℝ → ℝ)
    (hd : ∀ x ∈ Iic c, HasDerivWithinAt f 0 (Iic c) x)
    {x y : ℝ} (hx : x ≤ c) (hy : y ≤ c) : f x = f y := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ : ℝ => (0 : ℝ)) (C := 0) hd
    (fun _ _ => by simp only [norm_zero, le_rfl]) (convex_Iic c) hx hy
  have hz : f y - f x = 0 := norm_le_zero_iff.mp (by simpa only [zero_mul] using h)
  exact (sub_eq_zero.mp hz).symm

theorem lower_slope_Iic {c k : ℝ} (q q' : ℝ → ℝ)
    (hd : ∀ x ∈ Iic c, HasDerivWithinAt q (q' x) (Iic c) x)
    (hlo : ∀ x ∈ Iic c, k ≤ q' x)
    {a b : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    k * (b - a) ≤ q b - q a := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp only [sub_self, mul_zero, le_rfl]
  have hsub : Icc a b ⊆ Iic c := fun _ hx => hx.2.trans hbc
  have hc : ContinuousOn q (Icc a b) :=
    fun x hx => ((hd x (hsub hx)).mono hsub).continuousWithinAt
  have hi : ∀ x ∈ Ioo a b, HasDerivAt q (q' x) x := by
    intro x hx
    exact (hd x (hx.2.le.trans hbc)).hasDerivAt
      (Iic_mem_nhds (hx.2.trans_le hbc))
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope q q' hab hc hi
  have hk := hlo z (hz.2.le.trans hbc)
  rw [heq] at hk
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp hk

theorem not_tendsto_of_pos_lower_slope {c k A : ℝ} (q q' : ℝ → ℝ)
    (hk : 0 < k)
    (hd : ∀ x ∈ Iic c, HasDerivWithinAt q (q' x) (Iic c) x)
    (hlo : ∀ x ∈ Iic c, k ≤ q' x) :
    ¬ Tendsto q atBot (𝓝 A) := by
  intro hq
  have he : ∀ᶠ x : ℝ in atBot, A - 1 < q x ∧ q x < A + 1 := by
    exact (hq.eventually (eventually_gt_nhds (by linarith : A - 1 < A))).and
      (hq.eventually (eventually_lt_nhds (by linarith : A < A + 1)))
  obtain ⟨T, hT⟩ := eventually_atBot.mp he
  let b := min c T
  let a := b - 3 / k
  have hab : a < b := sub_lt_self b (div_pos (by norm_num) hk)
  have hbc : b ≤ c := min_le_left c T
  have hbT : b ≤ T := min_le_right c T
  have haT : a ≤ T := hab.le.trans hbT
  have hgrowth := lower_slope_Iic q q' hd hlo hab.le hbc
  have hthree : k * (b - a) = 3 := by
    dsimp only [a]
    field_simp [ne_of_gt hk]; ring
  rw [hthree] at hgrowth
  linarith only [hgrowth, (hT b hbT).2, (hT a haT).1]

theorem not_tendsto_of_pos_inverse_square_slope {c k A : ℝ}
    (q v : ℝ → ℝ) (hk : 0 < k)
    (hd : ∀ x ∈ Iic c,
      HasDerivWithinAt q (k / (v x) ^ 2) (Iic c) x)
    (hpos : ∀ x ∈ Iic c, 0 < v x)
    (hv : Tendsto v atBot (𝓝 0)) :
    ¬ Tendsto q atBot (𝓝 A) := by
  have he : ∀ᶠ x : ℝ in atBot, v x < 1 :=
    hv.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨T, hT⟩ := eventually_atBot.mp he
  let d := min c T
  have hsub : Iic d ⊆ Iic c := fun _ hx => hx.trans (min_le_left c T)
  have hd' : ∀ x ∈ Iic d,
      HasDerivWithinAt q (k / (v x) ^ 2) (Iic d) x :=
    fun x hx => (hd x (hsub hx)).mono hsub
  have hlo : ∀ x ∈ Iic d, k ≤ k / (v x) ^ 2 := by
    intro x hx
    have hpx := hpos x (hsub hx)
    have hlt := hT x (hx.trans (min_le_right c T))
    have hsq : (v x) ^ 2 ≤ 1 := by
      calc
        (v x) ^ 2 = v x * v x := by rw [pow_two]
        _ ≤ 1 * 1 := mul_le_mul hlt.le hlt.le hpx.le (by norm_num)
        _ = 1 := by norm_num
    apply (le_div_iff₀ (sq_pos_of_pos hpx)).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hk.le
  exact not_tendsto_of_pos_lower_slope q
    (fun x => k / (v x) ^ 2) hk hd' hlo

theorem coefficient_eq_zero_of_finite_limit {c k A : ℝ}
    (q v : ℝ → ℝ)
    (hd : ∀ x ∈ Iic c,
      HasDerivWithinAt q (k / (v x) ^ 2) (Iic c) x)
    (hpos : ∀ x ∈ Iic c, 0 < v x)
    (hv : Tendsto v atBot (𝓝 0)) (hq : Tendsto q atBot (𝓝 A)) : k = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hk | hk
  · have hdneg : ∀ x ∈ Iic c,
        HasDerivWithinAt (fun t => -q t) ((-k) / (v x) ^ 2) (Iic c) x := by
      intro x hx
      simpa only [neg_div] using (hd x hx).fun_neg
    exact (not_tendsto_of_pos_inverse_square_slope
      (A := -A) (fun t => -q t) v (neg_pos.mpr hk) hdneg hpos hv) hq.neg
  · exact (not_tendsto_of_pos_inverse_square_slope q v hk hd hpos hv) hq

end GiantVortex.PrivateScalarRayLimits

end
