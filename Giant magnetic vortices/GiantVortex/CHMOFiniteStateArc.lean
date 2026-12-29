module

public import GiantVortex.CHMOClampedFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Actual finite CHMO state arcs

These ordinary helpers use continuity and actual derivatives within the
closed time interval. They require no equation or C² extension outside that
interval. Uniqueness uses a Lipschitz bound proved on a ball containing the
two actual compact trajectory images, rather than global Lipschitzness of
the cubic field. Restriction, autonomous clock translation and concatenation
preserve this literal finite-arc predicate.
-/

public section

open Filter Set Metric
open scoped Topology NNReal

namespace GiantVortex.CHMOFiniteStateArc

/-- The literal original-field finite state-arc predicate. Empty and singleton
intervals keep their ordinary within-set meaning; no off-domain values or
derivatives are constrained. -/
@[expose] def IsStateArc (κ a b : ℝ) (Y : ℝ → (Fin 4 → ℝ)) : Prop :=
  ContinuousOn Y (Icc a b) ∧
    ∀ t ∈ Icc a b,
      HasDerivWithinAt Y (CHMOIVP.vectorField κ (Y t)) (Icc a b) t

/-- Restriction uses the actual within-interval derivative, including the
new endpoints, and imposes no artificial global regularity. -/
theorem stateArc_restrict {κ a b a' b' : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) (hsub : Icc a' b' ⊆ Icc a b) :
    IsStateArc κ a' b' Y :=
  ⟨hY.1.mono hsub, fun t ht => (hY.2 t (hsub ht)).mono hsub⟩

/-- A common autonomous clock shift changes only the actual time interval. -/
theorem stateArc_time_translate {κ a b : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) (s : ℝ) :
    IsStateArc κ (a - s) (b - s) (fun t => Y (t + s)) := by
  have hmap : MapsTo (fun t : ℝ => t + s) (Icc (a - s) (b - s)) (Icc a b) := by
    intro t ht
    constructor <;> linarith only [ht.1, ht.2]
  refine ⟨hY.1.comp (continuous_id.add continuous_const).continuousOn hmap, ?_⟩
  intro t ht
  have h := (hY.2 (t + s) (hmap ht)).scomp t
    ((hasDerivAt_id t).add_const s).hasDerivWithinAt hmap
  simpa only [Function.comp_def, id_eq, one_smul] using h

private theorem common_norm_bound {a b : ℝ} {Y Z : ℝ → (Fin 4 → ℝ)}
    (hY : ContinuousOn Y (Icc a b)) (hZ : ContinuousOn Z (Icc a b)) :
    ∃ R : ℝ≥0, ∀ t ∈ Icc a b, ‖Y t‖ ≤ (R : ℝ) ∧ ‖Z t‖ ≤ (R : ℝ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hY
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ
  let R : ℝ≥0 := ⟨max 0 (max C D), le_max_left _ _⟩
  refine ⟨R, ?_⟩
  intro t ht
  exact ⟨(hC t ht).trans ((le_max_left C D).trans (le_max_right 0 (max C D))),
    (hD t ht).trans ((le_max_right C D).trans (le_max_right 0 (max C D)))⟩

private theorem vectorField_lipschitzOn_closedBall (κ : ℝ) (R : ℝ≥0) :
    LipschitzOnWith (CHMOClampedFlow.lipschitzConstant κ R) (CHMOIVP.vectorField κ)
      (closedBall (0 : Fin 4 → ℝ) (R : ℝ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : ‖x‖ ≤ (R : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hy' : ‖y‖ ≤ (R : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hy
  simpa only [dist_eq_norm] using CHMOClampedFlow.vectorField_norm_sub_le κ R x y hx' hy'

/-- Any matching state, including either endpoint, determines both supplied
original-field arcs on the entire closed interval. Their actual compact images
produce the norm ball and local Lipschitz constant used in the proof. -/
theorem stateArc_unique (κ a b c : ℝ) (Y Z : ℝ → (Fin 4 → ℝ))
    (hc : c ∈ Icc a b) (hY : IsStateArc κ a b Y) (hZ : IsStateArc κ a b Z)
    (heq : Y c = Z c) : EqOn Y Z (Icc a b) := by
  obtain ⟨R, hR⟩ := common_norm_bound hY.1 hZ.1
  let K := CHMOClampedFlow.lipschitzConstant κ R
  let S : Set (Fin 4 → ℝ) := closedBall 0 (R : ℝ)
  have hlip : LipschitzOnWith K (CHMOIVP.vectorField κ) S :=
    vectorField_lipschitzOn_closedBall κ R
  have hYm : ∀ t ∈ Icc a b, Y t ∈ S := by
    intro t ht
    simpa only [S, mem_closedBall, dist_zero_right] using (hR t ht).1
  have hZm : ∀ t ∈ Icc a b, Z t ∈ S := by
    intro t ht
    simpa only [S, mem_closedBall, dist_zero_right] using (hR t ht).2
  have hleft : EqOn Y Z (Icc a c) := by
    have hsub : Icc a c ⊆ Icc a b := fun _ ht => ⟨ht.1, ht.2.trans hc.2⟩
    apply ODE_solution_unique_of_mem_Icc_left
      (v := fun _ => CHMOIVP.vectorField κ) (s := fun _ => S) (K := K)
      (fun _ _ => hlip) (hY.1.mono hsub) ?_ (fun t ht => hYm t (hsub ⟨ht.1.le, ht.2⟩))
      (hZ.1.mono hsub) ?_ (fun t ht => hZm t (hsub ⟨ht.1.le, ht.2⟩)) heq
    · intro t ht
      exact (hY.2 t (hsub ⟨ht.1.le, ht.2⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans hc.2⟩)
    · intro t ht
      exact (hZ.2 t (hsub ⟨ht.1.le, ht.2⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans hc.2⟩)
  have hright : EqOn Y Z (Icc c b) := by
    have hsub : Icc c b ⊆ Icc a b := fun _ ht => ⟨hc.1.trans ht.1, ht.2⟩
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => CHMOIVP.vectorField κ) (s := fun _ => S) (K := K)
      (fun _ _ => hlip) (hY.1.mono hsub) ?_ (fun t ht => hYm t (hsub ⟨ht.1, ht.2.le⟩))
      (hZ.1.mono hsub) ?_ (fun t ht => hZm t (hsub ⟨ht.1, ht.2.le⟩)) heq
    · intro t ht
      exact (hY.2 t (hsub ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hc.1.trans ht.1, ht.2⟩)
    · intro t ht
      exact (hZ.2 t (hsub ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hc.1.trans ht.1, ht.2⟩)
  simpa only [Icc_union_Icc_eq_Icc hc.1 hc.2] using hleft.union hright

/-- Matching endpoint states permit literal concatenation. The derivative at
the join is proved from its two actual one-sided derivatives with the same
vector-field value; no global differentiability of either input is assumed. -/
theorem stateArc_concat {κ a b c : ℝ} {Y Z : ℝ → (Fin 4 → ℝ)}
    (hab : a < b) (hbc : b < c)
    (hY : IsStateArc κ a b Y) (hZ : IsStateArc κ b c Z) (heq : Y b = Z b) :
    IsStateArc κ a c (fun t => if t ≤ b then Y t else Z t) := by
  let W : ℝ → (Fin 4 → ℝ) := fun t => if t ≤ b then Y t else Z t
  have hWY : EqOn W Y (Icc a b) := by
    intro t ht
    exact ite_eq_left ht.2
  have hWZ : EqOn W Z (Icc b c) := by
    intro t ht
    by_cases htb : t ≤ b
    · have htzero : t = b := le_antisymm htb ht.1
      simpa only [W, htzero, ite_eq_left le_rfl] using heq
    · exact ite_eq_right htb
  have hcont : ContinuousOn W (Icc a c) := by
    simpa only [Icc_union_Icc_eq_Icc hab.le hbc.le] using
      (hY.1.congr hWY).union_of_isClosed (hZ.1.congr hWZ) isClosed_Icc isClosed_Icc
  refine ⟨hcont, ?_⟩
  intro t ht
  rcases lt_trichotomy t b with htb | heqtime | hbt
  · have htleft : t ∈ Icc a b := ⟨ht.1, htb.le⟩
    have hd := (hY.2 t htleft).congr (fun s hs => hWY hs) (hWY htleft)
    rw [← hWY htleft] at hd
    apply hd.mono_of_mem_nhdsWithin
    have hnear : ∀ᶠ s : ℝ in 𝓝[Icc a c] t, s < b :=
      (eventually_lt_nhds htb).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hnear] with s hs hsb
    exact ⟨hs.1, hsb.le⟩
  · subst t
    have hbleft : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have hbright : b ∈ Icc b c := ⟨le_rfl, hbc.le⟩
    have hdY := (hY.2 b hbleft).congr (fun s hs => hWY hs) (hWY hbleft)
    have hdZ := (hZ.2 b hbright).congr (fun s hs => hWZ hs) (hWZ hbright)
    rw [← hWY hbleft] at hdY
    rw [← hWZ hbright] at hdZ
    simpa only [Icc_union_Icc_eq_Icc hab.le hbc.le] using hdY.union hdZ
  · have htright : t ∈ Icc b c := ⟨hbt.le, ht.2⟩
    have hd := (hZ.2 t htright).congr (fun s hs => hWZ hs) (hWZ htright)
    rw [← hWZ htright] at hd
    apply hd.mono_of_mem_nhdsWithin
    have hnear : ∀ᶠ s : ℝ in 𝓝[Icc a c] t, b < s :=
      (eventually_gt_nhds hbt).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hnear] with s hs hbs
    exact ⟨hbs.le, hs.2⟩

end GiantVortex.CHMOFiniteStateArc

end
