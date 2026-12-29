module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set Filter Metric
open scoped Topology NNReal

namespace GiantVortex.LinearIVP

local notation "E" => (Fin 4 → ℝ)

/-- Continuous coefficients have a common operator and spatial Lipschitz
bound on every finite time interval. No bound is supplied as a premise. -/
theorem exists_interval_coefficient_bound
    (A : ℝ → (E →L[ℝ] E)) (hA : Continuous A) (a b : ℝ) :
    ∃ K : ℝ≥0, (∀ t ∈ Icc a b, ‖A t‖ ≤ (K : ℝ)) ∧
      (∀ t ∈ Icc a b, LipschitzWith K (A t)) ∧
      (∀ t ∈ Icc a b, ∀ z : E, ‖A t z‖ ≤ (K : ℝ) * ‖z‖) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn
  let K : ℝ≥0 := NNReal.mk (max 0 C) (le_max_left _ _)
  have hnorm : ∀ t ∈ Icc a b, ‖A t‖ ≤ (K : ℝ) :=
    fun t ht => (hC t ht).trans (le_max_right 0 C)
  refine ⟨K, hnorm, ?_, ?_⟩
  · intro t ht
    exact ContinuousLinearMap.lipschitzWith_of_opNorm_le (hnorm t ht)
  · intro t ht z
    exact ((A t).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hnorm t ht) (norm_nonneg z))

/-- Every two supplied actual finite paths with the same Cauchy value agree
on the whole closed interval, including either endpoint initial time. -/
theorem finite_path_unique
    (A : ℝ → (E →L[ℝ] E)) (hA : Continuous A)
    (a b t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) (f g : ℝ → E)
    (hf : ContinuousOn f (Icc a b))
    (hdf : ∀ t ∈ Icc a b, HasDerivWithinAt f (A t (f t)) (Icc a b) t)
    (hg : ContinuousOn g (Icc a b))
    (hdg : ∀ t ∈ Icc a b, HasDerivWithinAt g (A t (g t)) (Icc a b) t)
    (heq : f t₀ = g t₀) : EqOn f g (Icc a b) := by
  obtain ⟨K, _, hlip, _⟩ := exists_interval_coefficient_bound A hA a b
  have hleft : EqOn f g (Icc a t₀) := by
    have hsub : Icc a t₀ ⊆ Icc a b := fun _ ht => ⟨ht.1, ht.2.trans ht₀.2⟩
    apply ODE_solution_unique_of_mem_Icc_left
      (v := fun t z => A t z) (s := fun _ => univ) (K := K)
      (fun t ht => (hlip t (hsub ⟨ht.1.le, ht.2⟩)).lipschitzOnWith)
      (hf.mono hsub) ?_ (fun _ _ => trivial)
      (hg.mono hsub) ?_ (fun _ _ => trivial) heq
    · intro t ht
      exact (hdf t (hsub ⟨ht.1.le, ht.2⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans ht₀.2⟩)
    · intro t ht
      exact (hdg t (hsub ⟨ht.1.le, ht.2⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans ht₀.2⟩)
  have hright : EqOn f g (Icc t₀ b) := by
    have hsub : Icc t₀ b ⊆ Icc a b := fun _ ht => ⟨ht₀.1.trans ht.1, ht.2⟩
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun t z => A t z) (s := fun _ => univ) (K := K)
      (fun t ht => (hlip t (hsub ⟨ht.1, ht.2.le⟩)).lipschitzOnWith)
      (hf.mono hsub) ?_ (fun _ _ => trivial)
      (hg.mono hsub) ?_ (fun _ _ => trivial) heq
    · intro t ht
      exact (hdf t (hsub ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans ht.1, ht.2⟩)
    · intro t ht
      exact (hdg t (hsub ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans ht.1, ht.2⟩)
  simpa only [Icc_union_Icc_eq_Icc ht₀.1 ht₀.2] using hleft.union hright

/-- Matching actual finite paths concatenate with the actual derivative at
the join. No derivative of the coefficient function or off-domain jet is used. -/
theorem concat_finite_paths
    (A : ℝ → (E →L[ℝ] E)) {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (f g : ℝ → E)
    (hf : ContinuousOn f (Icc a b))
    (hdf : ∀ t ∈ Icc a b, HasDerivWithinAt f (A t (f t)) (Icc a b) t)
    (hg : ContinuousOn g (Icc b c))
    (hdg : ∀ t ∈ Icc b c, HasDerivWithinAt g (A t (g t)) (Icc b c) t)
    (heq : f b = g b) :
    ContinuousOn (fun t => if t ≤ b then f t else g t) (Icc a c) ∧
      ∀ t ∈ Icc a c,
        HasDerivWithinAt (fun s => if s ≤ b then f s else g s)
          (A t (if t ≤ b then f t else g t)) (Icc a c) t := by
  let W : ℝ → E := fun t => if t ≤ b then f t else g t
  have hWf : EqOn W f (Icc a b) := fun _ ht => ite_eq_left ht.2
  have hWg : EqOn W g (Icc b c) := by
    intro t ht
    by_cases htb : t ≤ b
    · have htime : t = b := le_antisymm htb ht.1
      simpa only [W, htime, ite_eq_left le_rfl] using heq
    · exact ite_eq_right htb
  have hcont : ContinuousOn W (Icc a c) := by
    simpa only [Icc_union_Icc_eq_Icc hab.le hbc.le] using
      (hf.congr hWf).union_of_isClosed (hg.congr hWg) isClosed_Icc isClosed_Icc
  refine ⟨hcont, ?_⟩
  intro t ht
  rcases lt_trichotomy t b with htb | htime | hbt
  · have htf : t ∈ Icc a b := ⟨ht.1, htb.le⟩
    have hd := (hdf t htf).congr (fun s hs => hWf hs) (hWf htf)
    rw [← hWf htf] at hd
    apply hd.mono_of_mem_nhdsWithin
    have hnear : ∀ᶠ s : ℝ in 𝓝[Icc a c] t, s < b :=
      (eventually_lt_nhds htb).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hnear] with s hs hsb
    exact ⟨hs.1, hsb.le⟩
  · subst t
    have hbf : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have hbg : b ∈ Icc b c := ⟨le_rfl, hbc.le⟩
    have hdfW := (hdf b hbf).congr (fun s hs => hWf hs) (hWf hbf)
    have hdgW := (hdg b hbg).congr (fun s hs => hWg hs) (hWg hbg)
    rw [← hWf hbf] at hdfW
    rw [← hWg hbg] at hdgW
    simpa only [Icc_union_Icc_eq_Icc hab.le hbc.le] using hdfW.union hdgW
  · have htg : t ∈ Icc b c := ⟨hbt.le, ht.2⟩
    have hd := (hdg t htg).congr (fun s hs => hWg hs) (hWg htg)
    rw [← hWg htg] at hd
    apply hd.mono_of_mem_nhdsWithin
    have hnear : ∀ᶠ s : ℝ in 𝓝[Icc a c] t, b < s :=
      (eventually_gt_nhds hbt).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hnear] with s hs hbs
    exact ⟨hbs.le, hs.2⟩

/-- A finite time window admits a uniform positive local time step, valid
for every initial time in that window and every initial vector. This is a
local producer; it does not assert arbitrary-horizon existence. -/
theorem exists_uniform_local_linear_ivp
    (A : ℝ → (E →L[ℝ] E)) (hA : Continuous A) (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t₀ ∈ Icc a b, ∀ z₀ : E,
      ∃ f : ℝ → E, f t₀ = z₀ ∧
        ContinuousOn f (Icc (t₀ - δ) (t₀ + δ)) ∧
        ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
          HasDerivWithinAt f (A t (f t)) (Icc (t₀ - δ) (t₀ + δ)) t := by
  obtain ⟨K, _, hlip, hnorm⟩ := exists_interval_coefficient_bound A hA (a - 1) (b + 1)
  let δ : ℝ := 1 / (2 * (K : ℝ) + 1)
  have hden : 0 < 2 * (K : ℝ) + 1 := by positivity
  have hδ : 0 < δ := one_div_pos.mpr hden
  have hδone : δ ≤ 1 := by
    dsimp only [δ]
    exact (div_le_one hden).2 (by linarith only [K.coe_nonneg])
  have heq : (2 * (K : ℝ) + 1) * δ = 1 := by
    simp only [δ, one_div, mul_inv_cancel₀ (ne_of_gt hden)]
  have hsmall : 2 * (K : ℝ) * δ ≤ 1 := by nlinarith only [heq, hδ]
  refine ⟨δ, hδ, hδone, ?_⟩
  intro t₀ ht₀ z₀
  have hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc (a - 1) (b + 1) := by
    intro t ht
    constructor <;> linarith only [ht.1, ht.2, ht₀.1, ht₀.2, hδone]
  let radius : ℝ≥0 := NNReal.mk (‖z₀‖ + 1) (by positivity)
  let B : ℝ≥0 := NNReal.mk (2 * (K : ℝ) * (radius : ℝ)) (by positivity)
  let tinit : Icc (t₀ - δ) (t₀ + δ) :=
    ⟨t₀, by constructor <;> linarith only [hδ]⟩
  have hPL : IsPicardLindelof (fun t z => A t z) tinit z₀ radius 0 B K := by
    constructor
    · intro t ht
      exact (hlip t (hsub ht)).lipschitzOnWith
    · intro z _
      exact (hA.clm_apply continuous_const).continuousOn
    · intro t ht z hz
      have hdist : ‖z - z₀‖ ≤ ‖z₀‖ + 1 := by
        simpa only [mem_closedBall, dist_eq_norm, radius, NNReal.coe_mk] using hz
      have hzbound : ‖z‖ ≤ 2 * (radius : ℝ) := by
        change ‖z‖ ≤ 2 * (‖z₀‖ + 1)
        linarith only [norm_le_norm_sub_add z z₀, hdist]
      change ‖A t z‖ ≤ 2 * (K : ℝ) * (radius : ℝ)
      calc
        ‖A t z‖ ≤ (K : ℝ) * ‖z‖ := hnorm t (hsub ht) z
        _ ≤ (K : ℝ) * (2 * (radius : ℝ)) :=
          mul_le_mul_of_nonneg_left hzbound K.coe_nonneg
        _ = 2 * (K : ℝ) * (radius : ℝ) := by ring
    · change (B : ℝ) * max ((t₀ + δ) - t₀) (t₀ - (t₀ - δ)) ≤
        (radius : ℝ) - (0 : ℝ)
      have hleft : t₀ + δ - t₀ = δ := by ring
      have hright : t₀ - (t₀ - δ) = δ := by ring
      rw [hleft, hright, max_self, sub_zero]
      calc
        (B : ℝ) * δ = (radius : ℝ) * (2 * (K : ℝ) * δ) := by
          simp only [B, NNReal.coe_mk]
          ring
        _ ≤ (radius : ℝ) * 1 := mul_le_mul_of_nonneg_left hsmall radius.coe_nonneg
        _ = (radius : ℝ) := mul_one _
  obtain ⟨f, hf₀, hdf⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f, hf₀, HasDerivWithinAt.continuousOn hdf, hdf⟩

end GiantVortex.LinearIVP

end
