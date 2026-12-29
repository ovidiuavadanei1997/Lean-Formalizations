module

public import GiantVortex.CHMOArcEnergyBarrier
import GiantVortex.CHMOFiniteEvent
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Negative scalar nonreturn on an actual germ history and finite arc

The attached history is the literal supplied left germ before its cutoff
and the supplied finite state arc after it. Its equations are asserted only
on actual finite prefixes. A hypothetical return from a negative scalar
value produces a compact-prefix negative minimum and a last positive
crossing; the checked finite tilted-energy barrier excludes that segment.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.CHMOFiniteStateArc

/-- The literal cutoff history, with physical germ time t+X before time 0. -/
@[expose] noncomputable def attachedHistory (X : ℝ) (Ψ A : ℝ → ℝ)
    (Y : ℝ → (Fin 4 → ℝ)) (t : ℝ) : Fin 4 → ℝ :=
  if t ≤ 0 then CHMOIVP.state Ψ A (t + X) else Y t

/-- The complete matching Cauchy state includes the joining time. -/
theorem attachedHistory_eq_arc {X t : ℝ} {Ψ A : ℝ → ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hmatch : Y 0 = CHMOIVP.state Ψ A X) (ht : 0 ≤ t) :
    attachedHistory X Ψ A Y t = Y t := by
  by_cases htzero : t ≤ 0
  · have heq : t = 0 := le_antisymm htzero ht
    subst t
    simpa only [attachedHistory, ite_eq_left le_rfl, zero_add] using hmatch.symm
  · exact ite_eq_right htzero

/-- Every negative-time prefix of the literal history is an actual arc.
No equation beyond the supplied finite arc or cutoff is imposed. -/
theorem stateArc_attachedHistory {κ X F G a T : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hg : CHMO.IsLeftGerm κ X α F G Ψ A) (hY : IsStateArc κ 0 T Y)
    (hmatch : Y 0 = CHMOIVP.state Ψ A X) (ha : a < 0) (hT : 0 < T) :
    IsStateArc κ a T (attachedHistory X Ψ A Y) := by
  have hleft : IsStateArc κ a 0 (fun t => CHMOIVP.state Ψ A (t + X)) := by
    have hl := stateArc_time_translate
      (stateArc_of_leftGerm (a := a + X) (b := X) hg le_rfl) X
    simpa only [add_sub_cancel_right, sub_self] using hl
  have hjoin : (fun t => CHMOIVP.state Ψ A (t + X)) 0 = Y 0 := by
    simpa only [zero_add] using hmatch.symm
  exact stateArc_concat ha hT hleft hY hjoin

private theorem gauge_pair_at_history_seed {κ X F G u : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hg : CHMO.IsLeftGerm κ X α F G Ψ A) (hG : 0 < G) (hu : u ≤ 0) :
    0 < attachedHistory X Ψ A Y u 2 ∧ 0 < attachedHistory X Ψ A Y u 3 := by
  have hcut : u + X ≤ X := by linarith only [hu]
  have hpair := gauge_positive_at_cutoff_of_leftGerm α hG
    (CHMOFiniteEvent.leftGerm_restrict hg hcut)
  simp only [attachedHistory, ite_eq_left hu]
  exact hpair

private theorem last_crossing_before_negative_value {f : ℝ → ℝ} {a b r : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hab : a < b) (hr : 0 < r)
    (ha : r < f a) (hb : f b = -r) :
    ∃ d ∈ Icc a b, d < b ∧ f d = r ∧ ∀ x ∈ Ioo d b, f x < r := by
  obtain ⟨e, he, her⟩ := intermediate_value_Icc' hab.le hf
    (show r ∈ Icc (f b) (f a) by rw [hb]; exact ⟨by linarith only [hr], ha.le⟩)
  let level : Set ℝ := Icc a b ∩ f ⁻¹' {r}
  have hclosed : IsClosed level :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact level :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨d, hd, hlast⟩ := hcompact.exists_isGreatest ⟨e, he, her⟩
  have hdr : f d = r := hd.2
  have hdb : d < b := by
    apply lt_of_le_of_ne hd.1.2
    intro heq
    have hdbvalue : f d = -r := by rw [heq, hb]
    have hbad : r = -r := hdr.symm.trans hdbvalue
    linarith only [hr, hbad]
  refine ⟨d, hd.1, hdb, hdr, ?_⟩
  intro x hx
  by_contra hn
  obtain ⟨e, he, her⟩ := intermediate_value_Icc' hx.2.le
    (hf.mono (fun _ hu => ⟨hd.1.1.trans (hx.1.le.trans hu.1), hu.2⟩))
    (show r ∈ Icc (f b) (f x) by
      rw [hb]
      exact ⟨by linarith only [hr], le_of_not_gt hn⟩)
  have hemem : e ∈ level := ⟨⟨hd.1.1.trans (hx.1.le.trans he.1), he.2⟩, her⟩
  exact (hx.1.trans_le he.1).not_ge (hlast hemem)

/-- A negative scalar value cannot return to zero or become positive along
an actual finite CHMO arc attached to a genuine positive-gauge left germ.
The complete prefix, its minimum and crossing segment are constructed here. -/
theorem scalar_negative_nonreturn_of_leftGerm_stateArc {κ X F G T s t : ℝ}
    (α : Ioo (0 : ℝ) 2) {Ψ A : ℝ → ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hκ : 0 < κ) (hG : 0 < G) (hg : CHMO.IsLeftGerm κ X α F G Ψ A)
    (hY : IsStateArc κ 0 T Y) (hmatch : Y 0 = CHMOIVP.state Ψ A X)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hneg : Y s 0 < 0) : Y t 0 < 0 := by
  by_contra hreturn
  have htpos : 0 < t := hs.trans_lt hst
  have hT : 0 < T := htpos.trans_le ht
  let H : ℝ → (Fin 4 → ℝ) := attachedHistory X Ψ A Y
  have hHarc {u : ℝ} (hu : 0 ≤ u) : H u = Y u := attachedHistory_eq_arc hmatch hu
  have hHleft {u : ℝ} (hu : u ≤ 0) : H u = CHMOIVP.state Ψ A (u + X) := ite_eq_left hu
  have hleft : Tendsto (fun u : ℝ => Ψ (u + X)) atBot (𝓝 1) :=
    hg.psi_left.comp (tendsto_atBot_add_const_right atBot X tendsto_id)
  obtain ⟨d₀, hd₀⟩ := eventually_atBot.mp
    (hleft.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)))
  let a₀ : ℝ := min d₀ (-1)
  have ha₀ : a₀ < 0 := (min_le_right d₀ (-1)).trans_lt (by norm_num)
  have htail : ∀ u ≤ a₀, 0 < H u 0 := by
    intro u hu
    rw [hHleft (hu.trans ha₀.le)]
    exact hd₀ u (hu.trans (min_le_left _ _))
  have hH₀ : IsStateArc κ a₀ t H := stateArc_restrict
    (stateArc_attachedHistory hg hY hmatch ha₀ hT)
    (fun _ hu => ⟨hu.1, hu.2.trans ht⟩)
  have hsI : s ∈ Icc a₀ t := ⟨ha₀.le.trans hs, hst.le⟩
  have hcont₀ : ContinuousOn (fun u => H u 0) (Icc a₀ t) :=
    (continuous_apply 0).comp_continuousOn hH₀.1
  obtain ⟨c, hc, hminimum⟩ := isCompact_Icc.exists_isMinOn ⟨s, hsI⟩ hcont₀
  have hcneg : H c 0 < 0 := (hminimum hsI).trans_lt (by simpa only [hHarc hs] using hneg)
  have hca : a₀ < c := by
    apply lt_of_le_of_ne hc.1
    intro heq
    have hp := htail a₀ le_rfl
    rw [heq] at hp
    exact hcneg.not_ge hp.le
  have hct : c < t := by
    apply lt_of_le_of_ne hc.2
    intro heq
    have hnonneg : 0 ≤ H t 0 := by rw [hHarc htpos.le]; exact le_of_not_gt hreturn
    rw [heq] at hcneg
    exact hcneg.not_ge hnonneg
  have hgp₀ := gauge_quadrant_of_stateArc hH₀
    (gauge_pair_at_history_seed hg hG ha₀.le).1 (gauge_pair_at_history_seed hg hG ha₀.le).2
  have hcgt : -1 < H c 0 := by
    by_contra hn
    exact scalar_no_localMin_below_neg_one_on_stateArc hH₀ ⟨hca, hct⟩ hκ
      (hgp₀ c hc).1 (le_of_not_gt hn) hminimum.isLocalMinOn
  have hcderiv : H c 1 = 0 := by
    have hd := stateArc_coordinate_hasDerivWithinAt hH₀ hc 0
    change HasDerivWithinAt (fun u => H u 0) (H c 1) (Icc a₀ t) c at hd
    exact (hd.hasDerivAt (Icc_mem_nhds hca hct)).deriv.symm.trans
      (hminimum.isLocalMin (Icc_mem_nhds hca hct)).deriv_eq_zero
  let r : ℝ := -H c 0
  have hr : 0 < r := neg_pos.mpr hcneg
  have hrone : r < 1 := by dsimp only [r]; linarith only [hcgt]
  have hcr : H c 0 = -r := by simp only [r, neg_neg]
  have hlarge : ∀ᶠ u : ℝ in atBot, r < Ψ (u + X) :=
    hleft.eventually (eventually_gt_nhds hrone)
  obtain ⟨a₁, ha₁r, ha₁a₀⟩ := (hlarge.and (eventually_lt_atBot a₀)).exists
  have ha₁ : a₁ < 0 := ha₁a₀.trans ha₀
  have hH₁ : IsStateArc κ a₁ t H := stateArc_restrict
    (stateArc_attachedHistory hg hY hmatch ha₁ hT)
    (fun _ hu => ⟨hu.1, hu.2.trans ht⟩)
  have hminimum₁ : ∀ u ∈ Icc a₁ t, H c 0 ≤ H u 0 := by
    intro u hu
    by_cases hua₀ : u ≤ a₀
    · exact hcneg.le.trans (htail u hua₀).le
    · exact hminimum ⟨(lt_of_not_ge hua₀).le, hu.2⟩
  have hcont₁ : ContinuousOn (fun u => H u 0) (Icc a₁ c) :=
    ((continuous_apply 0).comp_continuousOn hH₁.1).mono
      (fun _ hu => ⟨hu.1, hu.2.trans hct.le⟩)
  have hstart : r < H a₁ 0 := by rw [hHleft ha₁.le]; exact ha₁r
  obtain ⟨d, hd, hdc, hdr, hupper⟩ := last_crossing_before_negative_value hcont₁
    (ha₁a₀.trans hca) hr hstart hcr
  have hsegment : IsStateArc κ d c H := stateArc_restrict hH₁
    (fun _ hu => ⟨hd.1.trans hu.1, hu.2.trans hct.le⟩)
  have hgp₁ := gauge_quadrant_of_stateArc hH₁
    (gauge_pair_at_history_seed hg hG ha₁.le).1 (gauge_pair_at_history_seed hg hG ha₁.le).2
  have hstrip : ∀ u ∈ Icc d c, |H u 0| ≤ r := by
    intro u hu
    apply abs_le.mpr
    constructor
    · rw [← hcr]
      exact hminimum₁ u ⟨hd.1.trans hu.1, hu.2.trans hct.le⟩
    · by_cases hud : u = d
      · simpa only [hud, hdr] using (le_rfl : r ≤ r)
      · by_cases huc : u = c
        · rw [huc, hcr]
          linarith only [hr]
        · exact (hupper u ⟨lt_of_le_of_ne hu.1 (Ne.symm hud), lt_of_le_of_ne hu.2 huc⟩).le
  exact no_scalar_symmetric_minimum_on_stateArc hdc hκ hr hsegment
    (hgp₁ d ⟨hd.1, hd.2.trans hct.le⟩).1 (hgp₁ d ⟨hd.1, hd.2.trans hct.le⟩).2
    hdr hcr hcderiv hstrip

end GiantVortex.CHMOFiniteStateArc

end
