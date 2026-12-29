module

public import GiantVortex.Frozen.InterfaceTheoremV1
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ordinary properties of the scalar half-height point of any supplied
literal interface BVP. No canonical point is defined, and no parameter-family
continuity or uniform affine-phase bound is assumed or claimed here. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.InterfaceHalfheight

/-- The literal BVP determines one and only one scalar half-height location. -/
theorem exists_unique_halfheight {β : Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) :
    ∃! s : ℝ, U.1 s = 1 / 2 := by
  obtain ⟨V, _hV, huniq, hs, _hH⟩ :=
    interface_exists_unique (β : ℝ) β.property.1 β.property.2
  have hUV : U = V := huniq U hU
  rw [← hUV] at hs
  have hm : StrictMono U.1 := strictMono_of_deriv_pos (fun x => (hs x).2.2.1)
  obtain ⟨a, ha⟩ := (hU.2.2.2.2.1.eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨b, hb⟩ := (hU.2.2.2.2.2.2.1.eventually
    (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hU.1.continuous
    ⟨a, ha.le⟩ ⟨b, hb.le⟩
  exact ⟨s, hs, fun t ht => hm.injective (ht.trans hs.symm)⟩

/-- A half-height location is bounded above in terms of the actual affine-phase
gauge value at zero and a positive lower coupling bound. No phase/tail bound is
an input; the preceding uniform gauge estimate can later bound this actual value. -/
theorem halfheight_le_of_gauge_at_zero {β : Ioo (0 : ℝ) 4} {b : ℝ}
    (hb : 0 < b) (hbβ : b ≤ (β : ℝ))
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U)
    {s : ℝ} (hhalf : U.1 s = 1 / 2) :
    s ≤ 4 * (U.2 0 + 1) / Real.sqrt b := by
  obtain ⟨V, _hV, huniq, hs, hH⟩ :=
    interface_exists_unique (β : ℝ) β.property.1 β.property.2
  have hUV : U = V := huniq U hU
  rw [← hUV] at hs hH
  have hroot : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hΓ0 : 0 < U.2 0 := (hs 0).2.2.2.1
  by_cases hs0 : 0 ≤ s
  · let F : ℝ → ℝ := fun x => U.1 x - U.2 x
    have hFd : Differentiable ℝ F :=
      (hU.1.differentiable (by norm_num)).fun_sub
        (hU.2.1.differentiable (by norm_num))
    have hmono : Monotone U.1 := monotone_of_deriv_nonneg
      (hU.1.differentiable (by norm_num)) (fun x => (hs x).2.2.1.le)
    have hFbound : ∀ x ∈ Icc 0 s, Real.sqrt b / 4 ≤ deriv F x := by
      intro x hx
      have hΦhalf : U.1 x ≤ 1 / 2 := by
        rw [← hhalf]
        exact hmono hx.2
      have hΦpos := (hs x).1
      have hΦsq : U.1 x ^ 2 ≤ 1 / 4 := by
        nlinarith only [hΦhalf, hΦpos, mul_nonneg hΦpos.le (sub_nonneg.mpr hΦhalf)]
      have hpotential : (9 / 32 : ℝ) * b ≤
          ((β : ℝ) / 2) * (1 - U.1 x ^ 2) ^ 2 := by
        have hsq : (9 / 16 : ℝ) ≤ (1 - U.1 x ^ 2) ^ 2 := by
          nlinarith only [hΦsq, sq_nonneg (1 - U.1 x ^ 2 - 3 / 4)]
        have h1 := mul_nonneg (sub_nonneg.mpr hbβ) (sq_nonneg (1 - U.1 x ^ 2))
        have h2 := mul_nonneg hb.le (sub_nonneg.mpr hsq)
        nlinarith only [h1, h2]
      have henergy : (9 / 32 : ℝ) * b ≤
          (deriv U.1 x) ^ 2 + (1 / 2 : ℝ) * (deriv U.2 x) ^ 2 := by
        have hg := mul_nonneg (sq_nonneg (U.2 x)) (sq_nonneg (U.1 x))
        nlinarith only [hH x, hpotential, hg]
      have hp := (hs x).2.2.1
      have hn := (hs x).2.2.2.2.2.1
      have hcross := mul_nonpos_of_nonneg_of_nonpos hp.le hn.le
      have hFsq : b / 16 ≤ (deriv U.1 x - deriv U.2 x) ^ 2 := by
        nlinarith only [henergy, hcross, sq_nonneg (deriv U.2 x), hb]
      have hnonneg : 0 ≤ deriv U.1 x - deriv U.2 x := by linarith only [hp, hn]
      have hqnonneg : 0 ≤ Real.sqrt b / 4 := by positivity
      have hq : (Real.sqrt b / 4) ^ 2 = b / 16 := by
        rw [div_pow, Real.sq_sqrt hb.le]
        norm_num
      have hle : Real.sqrt b / 4 ≤ deriv U.1 x - deriv U.2 x :=
        (sq_le_sq₀ hqnonneg hnonneg).mp (by rw [hq]; exact hFsq)
      simpa only [F, deriv_fun_sub (hU.1.differentiable (by norm_num) x)
        (hU.2.1.differentiable (by norm_num) x)] using hle
    have hsec := (convex_Icc (0 : ℝ) s).mul_sub_le_image_sub_of_le_deriv
      hFd.continuous.continuousOn hFd.differentiableOn
      (C := Real.sqrt b / 4)
      (fun x hx => hFbound x (interior_subset hx))
      0 ⟨le_rfl, hs0⟩ s ⟨hs0, le_rfl⟩ hs0
    dsimp only [F] at hsec
    rw [hhalf, sub_zero] at hsec
    have hu0 : 0 ≤ U.1 0 := (hs 0).1.le
    have hgs : 0 ≤ U.2 s := (hs s).2.2.2.1.le
    apply (le_div_iff₀ hroot).mpr
    nlinarith only [hsec, hu0, hgs]
  · have hsneg : s < 0 := lt_of_not_ge hs0
    have hr : 0 ≤ 4 * (U.2 0 + 1) / Real.sqrt b := by positivity
    exact hsneg.le.trans hr

end GiantVortex.InterfaceHalfheight

end
