module

public import GiantVortex.CHMOShootingExits
public import GiantVortex.CHMOClampRemoval
public import GiantVortex.CHMOArcEntry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-!
# Actual finite continuations of a non-exiting shooting germ

For each prescribed finite duration, the actual bounded auxiliary flow is
constructed on a strictly larger interval. Its first departure from the
positive-scalar, negative-velocity region is excluded. Before a putative
departure, the literal clamped velocity is negative, so the scalar stays
in the unit strip. The proved strip estimate removes the clamp on that
closed prefix, including its boundary. Strict radius containment and
continuity extend this same auxiliary trajectory as an original arc a
short distance past the boundary. The actual entry lemmas then give one
of the forbidden finite events, or finite IVP uniqueness excludes a
scalar double zero.

No strip persistence, trajectory containment, original global flow, or
global C² extension of a finite arc is an input. Compatible global gluing
and normal-endpoint limits are separate later tasks.
-/

public section

open Set Filter Metric
open scoped Topology NNReal

namespace GiantVortex.CHMONonexitFinite

open CHMO CHMOIVP CHMOFiniteStateArc CHMOFiniteEvent CHMOClampedFlow
open CHMOClampRemoval CHMOStrip CHMOShootingExits

private theorem clamp_coordinate_neg (R : ℝ≥0) (hR : 0 < (R : ℝ))
    (z : Fin 4 → ℝ) (hv : z 1 < 0) : clamp R z 1 < 0 := by
  exact max_lt_iff.mpr ⟨by linarith only [hR], (min_le_right _ _).trans_lt hv⟩

private theorem scalar_strictAnti_of_clamped_velocity_neg {κ b : ℝ} {R : ℝ≥0}
    {Y : ℝ → (Fin 4 → ℝ)} (hR : 0 < (R : ℝ))
    (hc : ContinuousOn Y (Icc 0 b))
    (hd : ∀ t ∈ Icc 0 b,
      HasDerivWithinAt Y (clampedField κ R (Y t)) (Icc 0 b) t)
    (hv : ∀ t ∈ Ioo 0 b, Y t 1 < 0) :
    StrictAntiOn (fun t => Y t 0) (Icc 0 b) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 b)
    ((continuous_apply 0).comp_continuousOn hc)
  · intro t ht
    have h := hasDerivWithinAt_pi.mp (hd t (interior_subset ht)) 0
    change HasDerivWithinAt (fun s => Y s 0) (clamp R (Y t) 1) (Icc 0 b) t at h
    exact h.mono interior_subset
  · intro t ht
    exact clamp_coordinate_neg R hR (Y t) (hv t (by simpa only [interior_Icc] using ht))

private theorem original_arc_on_strip_prefix {κ H b : ℝ} {R : ℝ≥0}
    {Y : ℝ → (Fin 4 → ℝ)} (_hb : 0 ≤ b) (hbH : b ≤ H)
    (hc : ContinuousOn Y (Icc 0 H))
    (hd : ∀ t ∈ Icc 0 H,
      HasDerivWithinAt Y (clampedField κ R (Y t)) (Icc 0 H) t)
    (hstrip : ∀ t ∈ Icc 0 b, |Y t 0| ≤ 1)
    (hinit : ‖Y 0‖ < (R : ℝ))
    (hbound : stripStateBound κ b (Y 0) < (R : ℝ)) :
    (∀ t ∈ Icc 0 b, ‖Y t‖ < (R : ℝ)) ∧ IsStateArc κ 0 b Y := by
  have hsub : Icc (0 : ℝ) b ⊆ Icc 0 H := fun _ ht => ⟨ht.1, ht.2.trans hbH⟩
  have hclosed : ∀ t ∈ Icc 0 b,
      HasDerivWithinAt Y (clampedField κ R (Y t)) (Icc 0 b) t :=
    fun t ht => (hd t (hsub ht)).mono hsub
  have hright : ∀ t ∈ Ico 0 b,
      HasDerivWithinAt Y (clampedField κ R (Y t)) (Ici t) t := by
    intro t ht
    exact (hclosed t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hremove := clamped_trajectory_original_on_strip κ 0 b R Y (hc.mono hsub)
    hright hstrip hinit (by simpa only [sub_zero] using hbound)
  refine ⟨hremove.1, hc.mono hsub, ?_⟩
  intro t ht
  have h := hclosed t ht
  rw [clampedField_eq_original_of_norm_le κ R (Y t) (hremove.1 t ht).le] at h
  exact h

private theorem extend_original_past_strict_prefix {κ H c : ℝ} {R : ℝ≥0}
    {Y : ℝ → (Fin 4 → ℝ)} (hc0 : 0 < c) (hcH : c < H)
    (hcont : ContinuousOn Y (Icc 0 H))
    (hd : ∀ t ∈ Icc 0 H,
      HasDerivWithinAt Y (clampedField κ R (Y t)) (Icc 0 H) t)
    (hprefix : ∀ t ∈ Icc 0 c, ‖Y t‖ < (R : ℝ)) :
    ∃ d, c < d ∧ d < H ∧ IsStateArc κ 0 d Y := by
  have hccont : ContinuousAt Y c :=
    (hcont c ⟨hc0.le, hcH.le⟩).continuousAt (Icc_mem_nhds hc0 hcH)
  have hnear : ∀ᶠ u : ℝ in 𝓝 c, ‖Y u‖ < (R : ℝ) ∧ u < H :=
    (hccont.norm.eventually (eventually_lt_nhds (hprefix c ⟨hc0.le, le_rfl⟩))).and
      (eventually_lt_nhds hcH)
  obtain ⟨d, hcd, hinterval⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (hnear.filter_mono nhdsWithin_le_nhds)
  have hdH : d < H := (hinterval ⟨hcd.le, le_rfl⟩).2
  have hsub : Icc (0 : ℝ) d ⊆ Icc 0 H := fun _ ht => ⟨ht.1, ht.2.trans hdH.le⟩
  have hinside : ∀ u ∈ Icc 0 d, ‖Y u‖ < (R : ℝ) := by
    intro u hu
    by_cases huc : u ≤ c
    · exact hprefix u ⟨hu.1, huc⟩
    · exact (hinterval ⟨(lt_of_not_ge huc).le, hu.2⟩).1
  refine ⟨d, hcd, hdH, hcont.mono hsub, ?_⟩
  intro t ht
  have h := (hd t (hsub ht)).mono hsub
  rw [clampedField_eq_original_of_norm_le κ R (Y t) (hinside t ht).le] at h
  exact h

/-- Every positive finite duration has an actual original-field state arc
from the supplied non-exiting germ's cutoff state, remaining strictly in
the decreasing scalar strip with positive gauge pair. The two explicit
seed inequalities and velocity sign are local data; persistence and radius
containment are proved here rather than supplied as hypotheses. -/
theorem exists_finite_nonexit_arc {κ X G : ℝ} (α : Ioo (0 : ℝ) 2)
    {Ψ A : ℝ → ℝ} (hκ : 0 < κ) (hG : 0 < G)
    (hg : IsLeftGerm κ X α (-1) G Ψ A)
    (hψ0 : 0 < Ψ X) (hψ1 : Ψ X < 1) (hv0 : deriv Ψ X < 0)
    (hminus : G ∉ lowerExitSet κ α) (hplus : G ∉ upperExitSet κ α)
    (T : ℝ) (hT : 0 < T) :
    ∃ Y : ℝ → (Fin 4 → ℝ), IsStateArc κ 0 T Y ∧ Y 0 = state Ψ A X ∧
      ∀ t ∈ Icc 0 T,
        0 < Y t 0 ∧ Y t 0 < 1 ∧ Y t 1 < 0 ∧ 0 < Y t 2 ∧ 0 < Y t 3 := by
  let z := state Ψ A X
  let H : ℝ≥0 := ⟨T + 1, by linarith only [hT]⟩
  have hTH : T < (H : ℝ) := by change T < T + 1; linarith
  let R : ℝ≥0 := continuationRadius κ H z
  have hR : 0 < (R : ℝ) :=
    (norm_nonneg z).trans_lt (norm_lt_continuationRadius κ H z)
  obtain ⟨φ, hφ, hφcont⟩ := exists_finite_flow κ R H 0 z
  have hz : z ∈ closedBall z (0 : ℝ) := by
    simp only [mem_closedBall, dist_self, le_refl]
  obtain ⟨hzero, hderiv⟩ := hφ z hz
  let Y : ℝ → (Fin 4 → ℝ) := fun t => φ (z, t)
  have hcont : ContinuousOn Y (Icc 0 (H : ℝ)) :=
    hφcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hz, ⟨by linarith only [H.coe_nonneg, ht.1], ht.2⟩⟩)
  have hd : ∀ t ∈ Icc 0 (H : ℝ),
      HasDerivWithinAt Y (clampedField κ R (Y t)) (Icc 0 (H : ℝ)) t := by
    have hsub : Icc (0 : ℝ) (H : ℝ) ⊆ Icc (-(H : ℝ)) (H : ℝ) := by
      intro t ht
      exact ⟨by linarith only [H.coe_nonneg, ht.1], ht.2⟩
    exact fun t ht => (hderiv t (hsub ht)).mono hsub
  have hzeroY : Y 0 = z := hzero
  have hψ0Y : 0 < Y 0 0 := by rw [hzeroY]; exact hψ0
  have hψ1Y : Y 0 0 < 1 := by rw [hzeroY]; exact hψ1
  have hv0Y : Y 0 1 < 0 := by rw [hzeroY]; exact hv0
  have hinit : ‖Y 0‖ < (R : ℝ) := by
    rw [hzeroY]
    exact norm_lt_continuationRadius κ H z
  have hbound : ∀ b, 0 ≤ b → b ≤ (H : ℝ) →
      stripStateBound κ b (Y 0) < (R : ℝ) := by
    intro b hb hbH
    rw [hzeroY]
    exact (stripStateBound_mono_duration κ z hb hbH).trans_lt
      (stripStateBound_lt_continuationRadius κ H z)
  have hsubT : Icc (0 : ℝ) T ⊆ Icc 0 (H : ℝ) := fun _ ht => ⟨ht.1, ht.2.trans hTH.le⟩
  have hcontT : ContinuousOn Y (Icc 0 T) := hcont.mono hsubT
  let m : ℝ → ℝ := fun t => min (Y t 0) (-(Y t 1))
  have hmcont : ContinuousOn m (Icc 0 T) :=
    ((continuous_apply 0).comp_continuousOn hcontT).inf
      ((continuous_apply 1).comp_continuousOn hcontT).neg
  let bad : Set ℝ := Icc 0 T ∩ m ⁻¹' Iic 0
  have hbadclosed : IsClosed bad :=
    hmcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbadcompact : IsCompact bad :=
    isCompact_Icc.of_isClosed_subset hbadclosed inter_subset_left
  have hgood : ∀ t ∈ Icc 0 T, 0 < Y t 0 ∧ Y t 1 < 0 := by
    intro t ht
    by_contra hnot
    have hbadvalue : m t ≤ 0 := by
      apply le_of_not_gt
      simpa only [m, lt_min_iff, neg_pos] using hnot
    obtain ⟨c, hc, hleast⟩ := hbadcompact.exists_isLeast ⟨t, ht, hbadvalue⟩
    have hcI : c ∈ Icc 0 T := hc.1
    have hc0 : 0 < c := by
      have hne : 0 ≠ c := by
        intro heq
        have hm0 : 0 < m 0 := lt_min hψ0Y (neg_pos.mpr hv0Y)
        exact (not_le_of_gt (heq ▸ hm0)) hc.2
      exact lt_of_le_of_ne hcI.1 hne
    have hcH : c < (H : ℝ) := hcI.2.trans_lt hTH
    have hbefore : ∀ u ∈ Ico 0 c, 0 < Y u 0 ∧ Y u 1 < 0 := by
      intro u hu
      have hmu : 0 < m u := by
        by_contra hn
        have hubad : u ∈ bad := ⟨⟨hu.1, hu.2.le.trans hcI.2⟩, le_of_not_gt hn⟩
        exact hu.2.not_ge (hleast hubad)
      simpa only [m, lt_min_iff, neg_pos] using hmu
    have hsubc : Icc (0 : ℝ) c ⊆ Icc 0 T := fun _ hu => ⟨hu.1, hu.2.trans hcI.2⟩
    let safe : Set ℝ := Icc 0 c ∩ m ⁻¹' Ici 0
    have hsafeclosed : IsClosed safe :=
      (hmcont.mono hsubc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hsafe : closure (Ico (0 : ℝ) c) ⊆ safe := by
      apply hsafeclosed.closure_subset_iff.mpr
      intro u hu
      exact ⟨⟨hu.1, hu.2.le⟩,
        (lt_min (hbefore u hu).1 (neg_pos.mpr (hbefore u hu).2)).le⟩
    have hweak : ∀ u ∈ Icc 0 c, 0 ≤ Y u 0 ∧ Y u 1 ≤ 0 := by
      intro u hu
      have humem : u ∈ closure (Ico (0 : ℝ) c) := by
        rw [closure_Ico hc0.ne]
        exact hu
      have hmnonneg : 0 ≤ min (Y u 0) (-(Y u 1)) := (hsafe humem).2
      exact ⟨hmnonneg.trans (min_le_left _ _),
        by linarith only [hmnonneg.trans (min_le_right _ _)]⟩
    have hcp : ContinuousOn Y (Icc 0 c) := hcontT.mono hsubc
    have hdp : ∀ u ∈ Icc 0 c,
        HasDerivWithinAt Y (clampedField κ R (Y u)) (Icc 0 c) u :=
      fun u hu => (hd u (hsubT (hsubc hu))).mono (hsubc.trans hsubT)
    have hanti := scalar_strictAnti_of_clamped_velocity_neg hR hcp hdp
      (fun u hu => (hbefore u ⟨hu.1.le, hu.2⟩).2)
    have hstrip : ∀ u ∈ Icc 0 c, |Y u 0| ≤ 1 := by
      intro u hu
      rw [abs_of_nonneg (hweak u hu).1]
      exact (hanti.antitoneOn ⟨le_rfl, hc0.le⟩ hu hu.1).trans hψ1Y.le
    obtain ⟨hinside, _⟩ := original_arc_on_strip_prefix hc0.le hcH.le hcont hd
      hstrip hinit (hbound c hc0.le hcH.le)
    obtain ⟨d, hcd, _, hextended⟩ :=
      extend_original_past_strict_prefix hc0 hcH hcont hd hinside
    have hd0 : 0 < d := hc0.trans hcd
    have hcint : c ∈ Ioo (0 : ℝ) d := ⟨hc0, hcd⟩
    have hcweak := hweak c ⟨hc0.le, le_rfl⟩
    by_cases hψzero : Y c 0 = 0
    · rcases lt_or_eq_of_le hcweak.2 with hvneg | hvzero
      · obtain ⟨e, he, heneg⟩ := lower_entry_of_stateArc hextended hcint hψzero hvneg
        apply hminus
        exact ⟨hG, X, Ψ, A, hg, d, Y, hd0, hextended, hzeroY,
          e, ⟨hc0.le.trans he.1.le, he.2.le⟩, heneg⟩
      · exact scalar_double_zero_excluded_on_stateArc hextended
          ⟨0, ⟨le_rfl, hd0.le⟩, ne_of_gt hψ0Y⟩ c ⟨hc0.le, hcd.le⟩ ⟨hψzero, hvzero⟩
    · have hψpos : 0 < Y c 0 := lt_of_le_of_ne hcweak.1 (Ne.symm hψzero)
      have hvnonneg : 0 ≤ Y c 1 :=
        neg_nonpos.mp ((min_le_iff.mp hc.2).resolve_left (not_le_of_gt hψpos))
      have hvzero : Y c 1 = 0 := le_antisymm hcweak.2 hvnonneg
      have hdv := (stateArc_coordinate_hasDerivWithinAt hextended
        ⟨hc0.le, hcd.le⟩ 1).hasDerivAt (Icc_mem_nhds hc0 hcd)
      change HasDerivAt (fun u => Y u 1)
        (κ ^ 2 * Y c 0 * (Y c 0 ^ 2 - 1 + Y c 2 ^ 2)) c at hdv
      have hleft : ∀ᶠ u : ℝ in 𝓝[<] c, Y u 1 ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_gt_nhds hc0).filter_mono nhdsWithin_le_nhds] with u huc hu0
        exact (hbefore u ⟨hu0.le, huc⟩).2.le
      have hacc := nonneg_deriv_of_nonpos_left hdv hvzero hleft
      have hfactor : 0 < κ ^ 2 * Y c 0 := mul_pos (sq_pos_of_pos hκ) hψpos
      have hW : 0 ≤ Y c 0 ^ 2 - 1 + Y c 2 ^ 2 :=
        (mul_nonneg_iff_of_pos_left hfactor).mp hacc
      have hseed := gauge_positive_at_cutoff_of_leftGerm α hG hg
      have hseedY : 0 < Y 0 2 ∧ 0 < Y 0 3 := by rw [hzeroY]; exact hseed
      have hgp := gauge_quadrant_of_stateArc hextended hseedY.1 hseedY.2 c ⟨hc0.le, hcd.le⟩
      obtain ⟨e, he, heupper⟩ := upper_entry_of_stateArc hextended hcint hκ hψpos hvzero
        hW hgp.1 hgp.2
      apply hplus
      exact ⟨hG, X, Ψ, A, hg, d, Y, hd0, hextended, hzeroY,
        e, ⟨hc0.le.trans he.1.le, he.2.le⟩, heupper⟩
  have hdT : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt Y (clampedField κ R (Y t)) (Icc 0 T) t :=
    fun t ht => (hd t (hsubT ht)).mono hsubT
  have hanti := scalar_strictAnti_of_clamped_velocity_neg hR hcontT hdT
    (fun t ht => (hgood t ⟨ht.1.le, ht.2.le⟩).2)
  have hstrip : ∀ t ∈ Icc 0 T, |Y t 0| ≤ 1 := by
    intro t ht
    rw [abs_of_pos (hgood t ht).1]
    exact (hanti.antitoneOn ⟨le_rfl, hT.le⟩ ht ht.1).trans hψ1Y.le
  obtain ⟨_, hactual⟩ := original_arc_on_strip_prefix hT.le hTH.le hcont hd hstrip hinit
    (hbound T hT.le hTH.le)
  have hseed := gauge_positive_at_cutoff_of_leftGerm α hG hg
  have hseedY : 0 < Y 0 2 ∧ 0 < Y 0 3 := by rw [hzeroY]; exact hseed
  have hgp := gauge_quadrant_of_stateArc hactual hseedY.1 hseedY.2
  refine ⟨Y, hactual, hzeroY, fun t ht => ?_⟩
  exact ⟨(hgood t ht).1,
    (hanti.antitoneOn ⟨le_rfl, hT.le⟩ ht ht.1).trans_lt hψ1Y,
    (hgood t ht).2, (hgp t ht).1, (hgp t ht).2⟩

end GiantVortex.CHMONonexitFinite

end
