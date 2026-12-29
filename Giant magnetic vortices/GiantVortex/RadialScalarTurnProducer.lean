module

public import GiantVortex.RadialScalarTurnNoReturn
public import GiantVortex.RadialMaximumPrinciple

/-! Ordinary first-turn construction from the origin trace. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialScalarTurn

/-- A negative derivative on the positive ray gives a larger value to its left. -/
theorem exists_left_value_gt_of_deriv_neg {φ : ℝ → ℝ} {x : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) (hx : 0 < x)
    (hneg : deriv φ x < 0) :
    ∃ t, 0 < t ∧ t < x ∧ φ x < φ t := by
  have hφ' : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) := hφ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hevent : ∀ᶠ y in 𝓝 x, 0 < y ∧ deriv φ y < 0 :=
    Filter.Eventually.and (Ioi_mem_nhds hx) ((hφ'.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx)).eventually_lt_const hneg)
  obtain ⟨l, u, hxlu, hsub⟩ := hevent.exists_Ioo_subset
  obtain ⟨t, hlt, htx⟩ := exists_between hxlu.1
  have hseg : Icc t x ⊆ Ioo l u := fun y hy => ⟨hlt.trans_le hy.1, hy.2.trans_lt hxlu.2⟩
  have hanti : StrictAntiOn φ (Icc t x) :=
    strictAntiOn_of_deriv_neg (convex_Icc t x)
      (hφ.continuousOn.mono fun y hy => (hsub (hseg hy)).1)
      (fun y hy => (hsub (hseg (interior_subset hy))).2)
  exact ⟨t, (hsub ⟨hlt, htx.trans hxlu.2⟩).1, htx, hanti ⟨le_rfl, htx.le⟩ ⟨htx.le, le_rfl⟩ htx⟩

/-- A negative derivative produces a negative turn with nonpositive radial forcing.
The origin trace places an interior maximum before the turn. -/
theorem exists_nonpos_turn_of_deriv_neg
    {φ g : ℝ → ℝ} {β x : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hφ0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ φ r)
    (horigin : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hβ : 0 ≤ β) (hg : AntitoneOn g (Ioi 0))
    (heq : ∀ r ∈ Ioi (0 : ℝ),
      deriv (deriv φ) r + r⁻¹ * deriv φ r =
        (g r + β * (φ r ^ 2 - 1)) * φ r)
    (hx : 0 < x) (hneg : deriv φ x < 0) :
    ∃ a, 0 < a ∧ deriv φ a < 0 ∧ g a + β * (φ a ^ 2 - 1) ≤ 0 := by
  obtain ⟨t, ht0, htx, hval⟩ := exists_left_value_gt_of_deriv_neg hφ hx hneg
  have htpos : 0 < φ t := (hφ0 x hx).trans_lt hval
  have hevent : ∀ᶠ y in 𝓝[>] (0 : ℝ), φ y < φ t := horigin.eventually_lt_const htpos
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  obtain ⟨d, hd0, hd⟩ := exists_between (lt_min ht0 hδ)
  have hdt : d < t := hd.trans_le (min_le_left _ _)
  have hdsmall : φ d < φ t := hsmall ⟨hd0, hd.trans_le (min_le_right _ _)⟩
  have hseg : Icc d x ⊆ Ioi (0 : ℝ) := fun y hy => hd0.trans_le hy.1
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, hdt.le, htx.le⟩ (hφ.continuousOn.mono hseg)
  have htc : φ t ≤ φ c := hmax ⟨hdt.le, htx.le⟩
  have hdc : d < c := lt_of_le_of_ne hc.1 (fun e => by subst c; exact (not_lt_of_ge htc) hdsmall)
  have hcx : c < x := lt_of_le_of_ne hc.2 (fun e => by subst c; exact (not_lt_of_ge htc) hval)
  have hlocal : IsLocalMax φ c := hmax.isLocalMax (Icc_mem_nhds hdc hcx)
  have hdd : deriv (deriv φ) c ≤ 0 := RadialOrigin.second_deriv_nonpos_of_localMax hlocal (hφ.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (hseg hc)))
  have hcpos : 0 < φ c := htpos.trans_le htc
  have hQc : g c + β * (φ c ^ 2 - 1) ≤ 0 := by
    have he := heq c (hseg hc)
    rw [hlocal.deriv_eq_zero, mul_zero, add_zero] at he
    exact nonpos_of_mul_nonpos_left (he.symm.le.trans hdd) hcpos
  obtain ⟨a, ha, hslope⟩ := exists_deriv_eq_slope φ hcx
    (hφ.continuousOn.mono fun y hy => (hseg hc).trans_le hy.1)
    ((hφ.differentiableOn (by norm_num)).mono fun y hy => (hseg hc).trans hy.1)
  have hap : 0 < a := (hseg hc).trans ha.1
  have haneg : deriv φ a < 0 := hslope.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr (hval.trans_le htc)) (sub_pos.mpr hcx))
  have hac : φ a ≤ φ c := hmax ⟨hc.1.trans ha.1.le, ha.2.le⟩
  have hQa : g a + β * (φ a ^ 2 - 1) ≤ 0 :=
    (add_le_add (hg (hseg hc) hap ha.1.le)
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ((sq_le_sq₀ (hφ0 a hap) hcpos.le).mpr hac) 1) hβ)).trans hQc
  exact ⟨a, hap, haneg, hQa⟩

end GiantVortex.RadialScalarTurn
end
