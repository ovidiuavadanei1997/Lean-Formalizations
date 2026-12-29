module

public import GiantVortex.CHMOArcQualitative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual initial-strip tails and finite-arc boundary entry

The whole initial tail follows from the supplied genuine leading limits.
Finite-path entry follows from actual coordinate derivatives on an interior
neighborhood; neither global C² extensions nor first-exit theorems are inputs.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.CHMOFiniteStateArc

/-- A genuine F=−1, G>0 germ has an entire earlier negative-cutoff tail in
the initial strip, rather than just one point with the desired signs. -/
theorem exists_left_strip_tail_of_leftGerm {κ X G : ℝ} (α : Ioo (0 : ℝ) 2)
    {Ψ A : ℝ → ℝ} (hG : 0 < G) (hg : CHMO.IsLeftGerm κ X α (-1) G Ψ A) :
    ∃ Y : ℝ, Y < X ∧ Y < 0 ∧ ∀ x ≤ Y,
      0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧ 0 < A x ∧ 0 < deriv A x := by
  have hψpos : ∀ᶠ x : ℝ in atBot, 0 < Ψ x :=
    hg.psi_left.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
  have hψneg : ∀ᶠ x : ℝ in atBot, (Ψ x - 1) / Real.exp ((α : ℝ) * x) < 0 :=
    hg.scalar_leading.eventually (eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0))
  have hvneg : ∀ᶠ x : ℝ in atBot, deriv Ψ x / Real.exp ((α : ℝ) * x) < 0 :=
    hg.scalar_derivative_leading.eventually (eventually_lt_nhds
      (show (α : ℝ) * (-1) < 0 by nlinarith only [α.property.1]))
  have hApos : ∀ᶠ x : ℝ in atBot, 0 < A x / Real.exp x :=
    hg.gauge_leading.eventually (eventually_gt_nhds hG)
  have hppos : ∀ᶠ x : ℝ in atBot, 0 < deriv A x / Real.exp x :=
    hg.gauge_derivative_leading.eventually (eventually_gt_nhds hG)
  have htail : ∀ᶠ x : ℝ in atBot,
      0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧ 0 < A x ∧ 0 < deriv A x := by
    filter_upwards [hψpos, hψneg, hvneg, hApos, hppos] with x hψ hφ hv hA hp
    have hφ' : Ψ x - 1 < 0 := by
      simpa only [zero_mul] using (div_lt_iff₀ (Real.exp_pos _)).mp hφ
    have hv' : deriv Ψ x < 0 := by
      simpa only [zero_mul] using (div_lt_iff₀ (Real.exp_pos _)).mp hv
    exact ⟨hψ, by linarith only [hφ'], hv',
      (div_pos_iff_of_pos_right (Real.exp_pos _)).mp hA,
      (div_pos_iff_of_pos_right (Real.exp_pos _)).mp hp⟩
  obtain ⟨B, hB⟩ := eventually_atBot.mp htail
  let Y : ℝ := min B (min X 0) - 1
  have hYB : Y ≤ B := by dsimp only [Y]; linarith only [min_le_left B (min X 0)]
  have hYX : Y < X := by
    dsimp only [Y]
    linarith only [min_le_right B (min X 0), min_le_left X 0]
  have hYzero : Y < 0 := by
    dsimp only [Y]
    linarith only [min_le_right B (min X 0), min_le_right X 0]
  exact ⟨Y, hYX, hYzero, fun x hx => hB x (hx.trans hYB)⟩

/-- At a zero approached through nonpositive values from the left, an
actual derivative is nonnegative. This is a one-sided slope-limit fact. -/
theorem nonneg_deriv_of_nonpos_left {f : ℝ → ℝ} {d c : ℝ}
    (hf : HasDerivAt f d c) (hzero : f c = 0)
    (hleft : ∀ᶠ x : ℝ in 𝓝[<] c, f x ≤ 0) : 0 ≤ d := by
  have hsl : Tendsto (slope f c) (𝓝[<] c) (𝓝 d) :=
    hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE c)
  apply ge_of_tendsto hsl
  filter_upwards [hleft, self_mem_nhdsWithin] with x hx hxc
  rw [slope_def_field, hzero, sub_zero]
  exact div_nonneg_of_nonpos hx (sub_nonpos.mpr hxc.le)

private theorem right_increase_of_hasDerivAt {f : ℝ → ℝ} {c d : ℝ}
    (hf : HasDerivAt f d c) (hd : 0 < d) :
    ∃ B : ℝ, c < B ∧ ∀ y ∈ Ioo c B, f c < f y := by
  have hsl : ∀ᶠ y in 𝓝[≠] c, 0 < slope f c y :=
    hf.tendsto_slope.eventually (eventually_gt_nhds hd)
  have hr : ∀ᶠ y in 𝓝[>] c, f c < f y := by
    filter_upwards [nhdsGT_le_nhdsNE c hsl, self_mem_nhdsWithin] with y hsy hy
    exact (slope_pos_iff_of_le hy.le).mp hsy
  obtain ⟨B, hB, hbf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  exact ⟨B, hB, fun y hy => hbf hy⟩

/-- An interior scalar zero with strictly negative actual velocity enters
the strict lower exit region before the finite arc ends. -/
theorem lower_entry_of_stateArc {κ a b c : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) (hc : c ∈ Ioo a b)
    (hzero : Y c 0 = 0) (hv : Y c 1 < 0) :
    ∃ d ∈ Ioo c b, Y d 0 < 0 := by
  have hd := stateArc_coordinate_hasDerivWithinAt hY ⟨hc.1.le, hc.2.le⟩ 0
  change HasDerivWithinAt (fun u => Y u 0) (Y c 1) (Icc a b) c at hd
  obtain ⟨B, hB, hdecrease⟩ := right_increase_of_hasDerivAt
    (hd.hasDerivAt (Icc_mem_nhds hc.1 hc.2)).neg (neg_pos.mpr hv)
  obtain ⟨d, hcd, hdb⟩ := exists_between (lt_min hB hc.2)
  have hless := hdecrease d ⟨hcd, hdb.trans_le (min_le_left _ _)⟩
  change -Y c 0 < -Y d 0 at hless
  refine ⟨d, ⟨hcd, hdb.trans_le (min_le_right _ _)⟩, ?_⟩
  rw [hzero] at hless
  linarith only [hless]

/-- At an interior stationary scalar state with nonnegative acceleration
gap and positive gauge pair, the actual arc enters the strict upper region.
The gap first grows by its positive derivative; then the actual scalar
acceleration makes the velocity strictly positive. -/
theorem upper_entry_of_stateArc {κ a b c : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) (hc : c ∈ Ioo a b) (hκ : 0 < κ)
    (hψ : 0 < Y c 0) (hv : Y c 1 = 0)
    (hW : 0 ≤ Y c 0 ^ 2 - 1 + Y c 2 ^ 2) (hA : 0 < Y c 2) (hp : 0 < Y c 3) :
    ∃ d ∈ Ioo c b, 0 < Y d 0 ∧ 0 < Y d 1 ∧ 0 < Y d 0 ^ 2 - 1 + Y d 2 ^ 2 := by
  let W : ℝ → ℝ := fun u => Y u 0 ^ 2 - 1 + Y u 2 ^ 2
  have hψd := stateArc_coordinate_hasDerivWithinAt hY ⟨hc.1.le, hc.2.le⟩ 0
  have hAd := stateArc_coordinate_hasDerivWithinAt hY ⟨hc.1.le, hc.2.le⟩ 2
  change HasDerivWithinAt (fun u => Y u 0) (Y c 1) (Icc a b) c at hψd
  change HasDerivWithinAt (fun u => Y u 2) (Y c 3) (Icc a b) c at hAd
  have hWderiv : HasDerivAt W (2 * Y c 0 * Y c 1 + 2 * Y c 2 * Y c 3) c := by
    have hd := (((hψd.hasDerivAt (Icc_mem_nhds hc.1 hc.2)).fun_pow 2).sub_const 1).fun_add
      ((hAd.hasDerivAt (Icc_mem_nhds hc.1 hc.2)).fun_pow 2)
    convert hd using 1
    ring
  have hWprime : 0 < 2 * Y c 0 * Y c 1 + 2 * Y c 2 * Y c 3 := by
    rw [hv]
    simpa only [mul_zero, zero_add] using
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hA) hp
  obtain ⟨BW, hcBW, hWinc⟩ := right_increase_of_hasDerivAt hWderiv hWprime
  have hψnear : ∀ᶠ u : ℝ in 𝓝[>] c, 0 < Y u 0 :=
    ((hψd.hasDerivAt (Icc_mem_nhds hc.1 hc.2)).continuousAt.eventually
      (eventually_gt_nhds hψ)).filter_mono nhdsWithin_le_nhds
  obtain ⟨Bψ, hcBψ, hψbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hψnear
  obtain ⟨d, hcd, hdsmall⟩ := exists_between (lt_min hc.2 (lt_min hcBW hcBψ))
  have hdb : d < b := hdsmall.trans_le (min_le_left _ _)
  have hdBW : d < BW := hdsmall.trans_le ((min_le_right b (min BW Bψ)).trans (min_le_left BW Bψ))
  have hdBψ : d < Bψ := hdsmall.trans_le ((min_le_right b (min BW Bψ)).trans (min_le_right BW Bψ))
  have hsub : Icc c d ⊆ Icc a b := fun _ hu => ⟨hc.1.le.trans hu.1, hu.2.trans hdb.le⟩
  have hvel : StrictMonoOn (fun u => Y u 1) (Icc c d) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun u => κ ^ 2 * Y u 0 * W u)
      (convex_Icc c d) (((continuous_apply 1).comp_continuousOn hY.1).mono hsub)
    · intro u hu
      exact (stateArc_coordinate_hasDerivWithinAt hY (hsub (interior_subset hu)) 1).mono
        (interior_subset.trans hsub)
    · intro u hu
      rw [interior_Icc] at hu
      have hψu : 0 < Y u 0 := hψbound ⟨hu.1, hu.2.trans hdBψ⟩
      have hWu : 0 < W u := hW.trans_lt (hWinc u ⟨hu.1, hu.2.trans hdBW⟩)
      exact mul_pos (mul_pos (sq_pos_of_pos hκ) hψu) hWu
  have hvd : 0 < Y d 1 := by
    simpa only [hv] using hvel ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩ hcd
  exact ⟨d, ⟨hcd, hdb⟩, hψbound ⟨hcd, hdBψ⟩, hvd,
    hW.trans_lt (hWinc d ⟨hcd, hdBW⟩)⟩

end GiantVortex.CHMOFiniteStateArc

end
