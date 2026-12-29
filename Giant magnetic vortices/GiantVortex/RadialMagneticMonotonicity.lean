module

public import GiantVortex.RadialMinimizerRegularity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Magnetic monotonicity and the upper bound from the equation and traces.
No strict scalar sign or scalar monotonicity is assumed. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialMagnetic

theorem weighted_deriv_nonpos_of_monotone {a : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (ha0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ a x)
    (haInf : Tendsto a atTop (𝓝 0))
    (hg : MonotoneOn (fun x : ℝ => x⁻¹ * deriv a x) (Ioi 0)) :
    ∀ x ∈ Ioi (0 : ℝ), x⁻¹ * deriv a x ≤ 0 := by
  intro x hx
  by_contra h
  have hgx : 0 < x⁻¹ * deriv a x := lt_of_not_ge h
  have hinc : StrictMonoOn a (Ici x) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici x) (ha.mono fun _ hy => lt_of_lt_of_le hx hy)
    intro y hy
    have hxy : x ≤ y := interior_subset hy
    have hy0 : 0 < y := lt_of_lt_of_le hx hxy
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hy0)).mp (hgx.trans_le (hg hx hy0 hxy))
  have hpos : 0 < a (x + 1) := (ha0 x hx).trans_lt
    (hinc (le_refl x) (by simp) (by linarith))
  have hlim : a (x + 1) ≤ 0 := ge_of_tendsto haInf
    ((eventually_ge_atTop (x + 1)).mono fun y hy => hinc.monotoneOn (by simp)
      (le_trans (by simp : x ≤ x + 1) hy) hy)
  exact (not_lt_of_ge hlim) hpos

theorem magnetic_monotonicity_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    MonotoneOn (fun x : ℝ => x⁻¹ * deriv U.2 x) (Ioi 0) ∧
      (∀ x ∈ Ioi (0 : ℝ), x⁻¹ * deriv U.2 x ≤ 0) ∧
      AntitoneOn U.2 (Ioi 0) ∧ (∀ x ∈ Ioi (0 : ℝ), U.2 x ≤ 1) := by
  obtain ⟨haC2, hdg⟩ := RadialVariation.magnetic_regularity_of_minimum hn hU hmin
  have hg : MonotoneOn (fun x : ℝ => x⁻¹ * deriv U.2 x) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
      (fun x hx => (hdg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hdg x (interior_subset hx)).deriv]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hU.2.2.2.1 x (interior_subset hx)).2)
      (sq_nonneg _)) (le_of_lt (interior_subset hx))
  obtain ⟨_, ha, _, hnonneg, _, ha0, _, haInf, _⟩ := hU
  have hgnonpos := weighted_deriv_nonpos_of_monotone ha (fun x hx => (hnonneg x hx).2) haInf hg
  have hanti : AntitoneOn U.2 (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ)) ha
      ((haC2.differentiableOn (by norm_num)).mono interior_subset)
    intro x hx
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr (interior_subset hx))).mp
      (by simpa only [mul_zero] using hgnonpos x (interior_subset hx))
  refine ⟨hg, hgnonpos, hanti, ?_⟩
  intro x hx
  apply ge_of_tendsto ha0
  filter_upwards [self_mem_nhdsWithin,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hx)] with y hy hyx
  exact hanti hy hx hyx.le

end GiantVortex.RadialMagnetic
end
