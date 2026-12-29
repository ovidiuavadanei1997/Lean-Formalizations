module

public import GiantVortex.CHMOClampedFlow
public import GiantVortex.CHMOStripBounds
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Removing the auxiliary clamp on a supplied scalar-strip interval

An earliest hit of a sufficiently large state radius is excluded by applying
the original-field strip estimate strictly before that hit. Only continuity
on the given compact interval is used. The finite auxiliary flow then gives
an actual original-field trajectory conditional on its scalar staying in the
strip; no persistence of the strip or global existence is asserted.
-/

public section

open Set Metric
open scoped Topology NNReal

namespace GiantVortex.CHMOClampRemoval

open CHMOClampedFlow CHMOStrip

/-- The explicit strip bound increases with nonnegative interval duration. -/
theorem stripStateBound_mono_duration (κ : ℝ) (z : Fin 4 → ℝ) {S T : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) : stripStateBound κ S z ≤ stripStateBound κ T z := by
  have hT : 0 ≤ T := hS.trans hST
  have hB := gaugeInitialBound_nonneg z
  have hexp : gaugeInitialBound z * Real.exp S ≤ gaugeInitialBound z * Real.exp T :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hST) hB
  have hsq := pow_le_pow_left₀ (mul_nonneg hB (Real.exp_pos S).le) hexp 2
  have hQ : stripAccelerationBound κ S z ≤ stripAccelerationBound κ T z := by
    unfold stripAccelerationBound
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (sq_nonneg κ)
  have hQT : stripAccelerationBound κ S z * S ≤ stripAccelerationBound κ T z * T :=
    mul_le_mul hQ hST hS (stripAccelerationBound_nonneg κ T z)
  unfold stripStateBound
  rw [abs_of_nonneg hS, abs_of_nonneg hT]
  exact add_le_add (add_le_add le_rfl hQT) hexp

/-- A clamped trajectory cannot first reach a radius exceeding the calculated
strip bound. The original equation is proved throughout the interval rather
than assumed on that interval. Empty intervals require no special extension. -/
theorem clamped_trajectory_original_on_strip (κ a b : ℝ) (R : ℝ≥0)
    (Y : ℝ → (Fin 4 → ℝ))
    (hY : ContinuousOn Y (Icc a b))
    (hYd : ∀ t ∈ Ico a b,
      HasDerivWithinAt Y (clampedField κ R (Y t)) (Ici t) t)
    (hstrip : ∀ t ∈ Icc a b, |Y t 0| ≤ 1)
    (hinit : ‖Y a‖ < (R : ℝ))
    (hR : stripStateBound κ (b - a) (Y a) < (R : ℝ)) :
    (∀ t ∈ Icc a b, ‖Y t‖ < (R : ℝ)) ∧
      ∀ t ∈ Ico a b,
        HasDerivWithinAt Y (CHMOIVP.vectorField κ (Y t)) (Ici t) t := by
  have hinside : ∀ t ∈ Icc a b, ‖Y t‖ < (R : ℝ) := by
    intro t ht
    by_contra hn
    let H : Set ℝ := Icc a b ∩ (fun s : ℝ => ‖Y s‖) ⁻¹' Ici (R : ℝ)
    have hHcompact : IsCompact H :=
      (continuous_norm.comp_continuousOn hY).upperSemicontinuousOn.isCompact_inter_preimage_Ici
        isCompact_Icc (R : ℝ)
    have hHnonempty : H.Nonempty := ⟨t, ht, le_of_not_gt hn⟩
    obtain ⟨c, hcH, hcleast⟩ := hHcompact.exists_isLeast hHnonempty
    have hcI : c ∈ Icc a b := hcH.1
    have hcR : (R : ℝ) ≤ ‖Y c‖ := hcH.2
    have hac : a < c := by
      by_contra h
      have hca : c = a := le_antisymm (le_of_not_gt h) hcI.1
      rw [hca] at hcR
      exact not_le_of_gt hinit hcR
    have hbefore : ∀ s ∈ Ico a c, ‖Y s‖ < (R : ℝ) := by
      intro s hs
      by_contra h
      have hsH : s ∈ H := ⟨⟨hs.1, hs.2.le.trans hcI.2⟩, le_of_not_gt h⟩
      exact not_le_of_gt hs.2 (hcleast hsH)
    have hprefix : ContinuousOn Y (Icc a c) :=
      hY.mono (fun _ hs => ⟨hs.1, hs.2.trans hcI.2⟩)
    have horiginal : ∀ s ∈ Ico a c,
        HasDerivWithinAt Y (CHMOIVP.vectorField κ (Y s)) (Ici s) s := by
      intro s hs
      have h := hYd s ⟨hs.1, hs.2.trans_le hcI.2⟩
      rw [clampedField_eq_original_of_norm_le κ R (Y s) (hbefore s hs).le] at h
      exact h
    have hprefixstrip : ∀ s ∈ Icc a c, |Y s 0| ≤ 1 :=
      fun s hs => hstrip s ⟨hs.1, hs.2.trans hcI.2⟩
    have hbound := state_bound_on_strip κ a c Y hprefix horiginal hprefixstrip c ⟨hac.le, le_rfl⟩
    have hmono := stripStateBound_mono_duration κ (Y a) (sub_nonneg.mpr hac.le)
      (sub_le_sub_right hcI.2 a)
    exact not_lt_of_ge hcR (hbound.trans_lt (hmono.trans_lt hR))
  refine ⟨hinside, ?_⟩
  intro t ht
  have h := hYd t ht
  rw [clampedField_eq_original_of_norm_le κ R (Y t) (hinside t ⟨ht.1, ht.2.le⟩).le] at h
  exact h

/-- Literal radius exceeding both the initial state norm and the calculated
finite strip bound. -/
@[expose] noncomputable def continuationRadius (κ : ℝ) (T : ℝ≥0) (z : Fin 4 → ℝ) : ℝ≥0 :=
  ⟨1 + ‖z‖ + stripStateBound κ T z, by
    have hC := stripStateBound_nonneg κ T z
    positivity⟩

theorem norm_lt_continuationRadius (κ : ℝ) (T : ℝ≥0) (z : Fin 4 → ℝ) :
    ‖z‖ < (continuationRadius κ T z : ℝ) := by
  change ‖z‖ < 1 + ‖z‖ + stripStateBound κ T z
  linarith only [stripStateBound_nonneg κ T z]

theorem stripStateBound_lt_continuationRadius (κ : ℝ) (T : ℝ≥0) (z : Fin 4 → ℝ) :
    stripStateBound κ T z < (continuationRadius κ T z : ℝ) := by
  change stripStateBound κ T z < 1 + ‖z‖ + stripStateBound κ T z
  linarith only [norm_nonneg z]

/-- The genuinely constructed finite clamped flow supplies a trajectory
whose equation is the original CHMO equation whenever its actual scalar
coordinate stays in the strip. The radius inequalities are produced from
the literal radius; only strip persistence remains conditional. -/
theorem exists_finite_trajectory_original_if_strip (κ : ℝ) (T : ℝ≥0) (z : Fin 4 → ℝ) :
    ∃ Y : ℝ → (Fin 4 → ℝ), Y 0 = z ∧ ContinuousOn Y (Icc 0 (T : ℝ)) ∧
      (∀ t ∈ Ico 0 (T : ℝ),
        HasDerivWithinAt Y (clampedField κ (continuationRadius κ T z) (Y t)) (Ici t) t) ∧
      ((∀ t ∈ Icc 0 (T : ℝ), |Y t 0| ≤ 1) →
        (∀ t ∈ Icc 0 (T : ℝ), ‖Y t‖ < (continuationRadius κ T z : ℝ)) ∧
          ∀ t ∈ Ico 0 (T : ℝ),
            HasDerivWithinAt Y (CHMOIVP.vectorField κ (Y t)) (Ici t) t) := by
  obtain ⟨α, hα, hαcont⟩ := exists_finite_flow κ (continuationRadius κ T z) T 0 z
  have hz : z ∈ closedBall z (0 : ℝ) := by
    simp only [mem_closedBall, dist_self, le_refl]
  obtain ⟨hzero, hderiv⟩ := hα z hz
  have hcont : ContinuousOn (fun t => α (z, t)) (Icc 0 (T : ℝ)) := by
    exact hαcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hz, ⟨by linarith only [T.coe_nonneg, ht.1], ht.2⟩⟩)
  have hright : ∀ t ∈ Ico 0 (T : ℝ),
      HasDerivWithinAt (fun s => α (z, s))
        (clampedField κ (continuationRadius κ T z) (α (z, t))) (Ici t) t := by
    intro t ht
    have htleft : -(T : ℝ) ≤ t := by linarith only [T.coe_nonneg, ht.1]
    exact (hderiv t ⟨htleft, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨htleft, ht.2⟩)
  refine ⟨(fun t => α (z, t)), hzero, hcont, hright, ?_⟩
  intro hstrip
  have hinit : ‖α (z, 0)‖ < (continuationRadius κ T z : ℝ) := by
    rw [hzero]
    exact norm_lt_continuationRadius κ T z
  have hR : stripStateBound κ ((T : ℝ) - 0) (α (z, 0)) <
      (continuationRadius κ T z : ℝ) := by
    rw [sub_zero, hzero]
    exact stripStateBound_lt_continuationRadius κ T z
  exact clamped_trajectory_original_on_strip κ 0 T (continuationRadius κ T z)
    (fun t => α (z, t)) hcont hright hstrip hinit hR

end GiantVortex.CHMOClampRemoval

end
