module

public import GiantVortex.CHMOFiniteStateArc
public import GiantVortex.CHMOGermUniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qualitative comparisons on actual finite CHMO arcs

All propagation statements use the literal within-interval state equation.
The gauge quadrant is preserved without a scalar sign hypothesis. A scalar
double zero is compared with the actual zero-scalar affine-gauge trajectory,
so uniqueness applies in both directions and at the interval endpoints.
-/

public section

open Filter Set
open scoped Topology

namespace GiantVortex.CHMOFiniteStateArc

theorem stateArc_coordinate_hasDerivWithinAt {κ a b : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) {t : ℝ} (ht : t ∈ Icc a b) (i : Fin 4) :
    HasDerivWithinAt (fun s => Y s i) (CHMOIVP.vectorField κ (Y t) i) (Icc a b) t :=
  hasDerivWithinAt_pi.mp (hY.2 t ht) i

private theorem coordinate_continuousOn {κ a b : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) (i : Fin 4) :
    ContinuousOn (fun t => Y t i) (Icc a b) :=
  (continuous_apply i).comp_continuousOn hY.1

private theorem monotoneOn_Icc_of_within_nonneg {a b : ℝ} {f d : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (hs : ∀ t ∈ Ioo a b, 0 ≤ d t) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hf
  · intro t ht
    exact (hd t (interior_subset ht)).mono interior_subset
  · simpa only [interior_Icc] using hs

/-- The gauge position and velocity stay strictly positive throughout an
actual forward arc. No scalar sign or normal endpoint is required. -/
theorem gauge_quadrant_of_stateArc {κ a b : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) (hA : 0 < Y a 2) (hV : 0 < Y a 3) :
    ∀ t ∈ Icc a b, 0 < Y t 2 ∧ 0 < Y t 3 := by
  have hcA := coordinate_continuousOn hY 2
  have hcV := coordinate_continuousOn hY 3
  have hmono : MonotoneOn (fun t => Y t 2 * Y t 3) (Icc a b) := by
    apply monotoneOn_Icc_of_within_nonneg (hcA.mul hcV)
    · intro t ht
      have h₂ := stateArc_coordinate_hasDerivWithinAt hY ht 2
      have h₃ := stateArc_coordinate_hasDerivWithinAt hY ht 3
      change HasDerivWithinAt (fun s => Y s 2) (Y t 3) (Icc a b) t at h₂
      change HasDerivWithinAt (fun s => Y s 3) (Y t 0 ^ 2 * Y t 2) (Icc a b) t at h₃
      exact h₂.fun_mul h₃
    · intro t _
      nlinarith [sq_nonneg (Y t 3), sq_nonneg (Y t 0 * Y t 2)]
  intro t ht
  have hp : 0 < Y t 2 * Y t 3 :=
    lt_of_lt_of_le (mul_pos hA hV) (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
  have hAt : 0 < Y t 2 := by
    by_contra hbad
    have hnonpos : Y t 2 ≤ 0 := le_of_not_gt hbad
    obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc' ht.1
      (hcA.mono (fun _ hu => ⟨hu.1, hu.2.trans ht.2⟩)) ⟨hnonpos, hA.le⟩
    change Y s 2 = 0 at hzero
    have hps : 0 < Y s 2 * Y s 3 := lt_of_lt_of_le (mul_pos hA hV)
      (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ⟨hs.1, hs.2.trans ht.2⟩ hs.1)
    rw [hzero, zero_mul] at hps
    exact (lt_irrefl 0) hps
  exact ⟨hAt, (mul_pos_iff.mp hp).resolve_right (fun h => (not_lt_of_gt hAt) h.1) |>.2⟩

/-- The positive gauge components are also nondecreasing on the arc. -/
theorem gauge_monotone_of_stateArc {κ a b : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) (hA : 0 < Y a 2) (hV : 0 < Y a 3) :
    MonotoneOn (fun t => Y t 2) (Icc a b) ∧
      MonotoneOn (fun t => Y t 3) (Icc a b) := by
  have hp := gauge_quadrant_of_stateArc hY hA hV
  constructor
  · apply monotoneOn_Icc_of_within_nonneg (coordinate_continuousOn hY 2)
    · intro t ht
      exact stateArc_coordinate_hasDerivWithinAt hY ht 2
    · intro t ht
      exact (hp t ⟨ht.1.le, ht.2.le⟩).2.le
  · apply monotoneOn_Icc_of_within_nonneg (coordinate_continuousOn hY 3)
    · intro t ht
      exact stateArc_coordinate_hasDerivWithinAt hY ht 3
    · intro t ht
      change 0 ≤ Y t 0 ^ 2 * Y t 2
      exact mul_nonneg (sq_nonneg _) (hp t ⟨ht.1.le, ht.2.le⟩).1.le

/-- A scalar double zero determines the whole finite state arc, in both
time directions, including either endpoint. -/
theorem stateArc_eq_affineGauge_of_scalar_double_zero {κ a b c : ℝ}
    {Y : ℝ → (Fin 4 → ℝ)} (hY : IsStateArc κ a b Y) (hc : c ∈ Icc a b)
    (hψ : Y c 0 = 0) (hv : Y c 1 = 0) :
    ∀ t ∈ Icc a b, Y t = ![0, 0, Y c 2 + Y c 3 * (t - c), Y c 3] := by
  let Z : ℝ → (Fin 4 → ℝ) := fun t => ![0, 0, Y c 2 + Y c 3 * (t - c), Y c 3]
  have hd : ∀ t, HasDerivAt Z (CHMOIVP.vectorField κ (Z t)) t := by
    intro t
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const t 0
    · change HasDerivAt (fun _ : ℝ => (0 : ℝ))
        (κ ^ 2 * 0 * (0 ^ 2 - 1 + (Y c 2 + Y c 3 * (t - c)) ^ 2)) t
      simpa only [mul_zero, zero_mul] using
        (hasDerivAt_const t (0 : ℝ))
    · change HasDerivAt (fun s => Y c 2 + Y c 3 * (s - c)) (Y c 3) t
      simpa only [mul_one] using
        (((hasDerivAt_id' t).sub_const c).const_mul (Y c 3)).const_add (Y c 2)
    · change HasDerivAt (fun _ : ℝ => Y c 3) ((0 : ℝ) ^ 2 * (Y c 2 + Y c 3 * (t-c))) t
      simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using hasDerivAt_const t (Y c 3)
  have hcontZ : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hZ : IsStateArc κ a b Z :=
    ⟨hcontZ.continuousOn, fun t _ => (hd t).hasDerivWithinAt⟩
  have hmatch : Y c = Z c := by
    ext i
    fin_cases i <;> simp [Z, hψ, hv]
  exact stateArc_unique κ a b c Y Z hc hY hZ hmatch

/-- A nonzero scalar value anywhere on the finite arc excludes a scalar
double zero everywhere else, including at the endpoints. -/
theorem scalar_double_zero_excluded_on_stateArc {κ a b : ℝ}
    {Y : ℝ → (Fin 4 → ℝ)} (hY : IsStateArc κ a b Y)
    (hnonzero : ∃ s ∈ Icc a b, Y s 0 ≠ 0) :
    ∀ c ∈ Icc a b, ¬ (Y c 0 = 0 ∧ Y c 1 = 0) := by
  intro c hc hzero
  obtain ⟨s, hs, hne⟩ := hnonzero
  have heq := stateArc_eq_affineGauge_of_scalar_double_zero hY hc hzero.1 hzero.2 s hs
  exact hne (congrArg (fun z : Fin 4 → ℝ => z 0) heq)

private theorem positive_triple_on_Icc {a b : ℝ} {f g h df dg dh : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hh : ContinuousOn h (Icc a b))
    (hdf : ∀ t ∈ Icc a b, HasDerivWithinAt f (df t) (Icc a b) t)
    (hdg : ∀ t ∈ Icc a b, HasDerivWithinAt g (dg t) (Icc a b) t)
    (hdh : ∀ t ∈ Icc a b, HasDerivWithinAt h (dh t) (Icc a b) t)
    (ha : 0 < f a ∧ 0 < g a ∧ 0 < h a)
    (hsign : ∀ t ∈ Ioo a b, 0 < f t → 0 < g t → 0 < h t →
      0 ≤ df t ∧ 0 ≤ dg t ∧ 0 ≤ dh t) :
    ∀ t ∈ Icc a b, 0 < f t ∧ 0 < g t ∧ 0 < h t := by
  let m : ℝ → ℝ := fun t => min (f t) (min (g t) (h t))
  let bad : Set ℝ := Icc a b ∩ m ⁻¹' Iic 0
  have hclosed : IsClosed bad :=
    (hf.inf (hg.inf hh)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact : IsCompact bad :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  intro t ht
  by_contra hbad
  have hmt : m t ≤ 0 := by
    have hn : ¬ 0 < m t := by simpa only [m, lt_min_iff] using hbad
    exact le_of_not_gt hn
  obtain ⟨c, hc⟩ := hcompact.exists_isLeast ⟨t, ht, hmt⟩
  have hcab : c ∈ Icc a b := hc.1.1
  have hac : a < c := by
    have hne : a ≠ c := by
      intro heq
      have hma : 0 < m a := by simpa only [m, lt_min_iff] using ha
      exact (not_le_of_gt (heq ▸ hma)) hc.1.2
    exact lt_of_le_of_ne hcab.1 hne
  have hsub : Icc a c ⊆ Icc a b := fun _ hu => ⟨hu.1, hu.2.trans hcab.2⟩
  have hgood : ∀ s ∈ Ioo a c, 0 < f s ∧ 0 < g s ∧ 0 < h s := by
    intro s hs
    have hms : 0 < m s := by
      by_contra hn
      have hcs := hc.2 ⟨⟨hs.1.le, hs.2.le.trans hcab.2⟩, le_of_not_gt hn⟩
      exact (not_le_of_gt hs.2) hcs
    simpa only [m, lt_min_iff] using hms
  have hsign' : ∀ s ∈ Ioo a c, 0 ≤ df s ∧ 0 ≤ dg s ∧ 0 ≤ dh s := by
    intro s hs
    exact hsign s ⟨hs.1, hs.2.trans_le hcab.2⟩
      (hgood s hs).1 (hgood s hs).2.1 (hgood s hs).2.2
  have hmf : MonotoneOn f (Icc a c) := monotoneOn_Icc_of_within_nonneg (hf.mono hsub)
    (fun s hs => (hdf s (hsub hs)).mono hsub) (fun s hs => (hsign' s hs).1)
  have hmg : MonotoneOn g (Icc a c) := monotoneOn_Icc_of_within_nonneg (hg.mono hsub)
    (fun s hs => (hdg s (hsub hs)).mono hsub) (fun s hs => (hsign' s hs).2.1)
  have hmh : MonotoneOn h (Icc a c) := monotoneOn_Icc_of_within_nonneg (hh.mono hsub)
    (fun s hs => (hdh s (hsub hs)).mono hsub) (fun s hs => (hsign' s hs).2.2)
  have hmc : 0 < m c := by
    simp only [m, lt_min_iff]
    exact ⟨ha.1.trans_le (hmf ⟨le_rfl, hac.le⟩ ⟨hac.le, le_rfl⟩ hac.le),
      ha.2.1.trans_le (hmg ⟨le_rfl, hac.le⟩ ⟨hac.le, le_rfl⟩ hac.le),
      ha.2.2.trans_le (hmh ⟨le_rfl, hac.le⟩ ⟨hac.le, le_rfl⟩ hac.le)⟩
  exact (not_le_of_gt hmc) hc.1.2

/-- Literal upper-region invariance on an actual finite arc. The proof
constructs a hypothetical first hit from compactness and excludes it using
the state-coordinate derivatives; no exit theorem is an input. -/
theorem upper_region_of_stateArc {κ a b : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ a b Y) (hA : 0 < Y a 2) (hV : 0 < Y a 3)
    (hψ : 0 < Y a 0) (hv : 0 < Y a 1)
    (hW : 0 < Y a 0 ^ 2 - 1 + Y a 2 ^ 2) :
    ∀ t ∈ Icc a b, 0 < Y t 0 ∧ 0 < Y t 1 ∧
      0 < Y t 0 ^ 2 - 1 + Y t 2 ^ 2 := by
  have hp := gauge_quadrant_of_stateArc hY hA hV
  apply positive_triple_on_Icc (coordinate_continuousOn hY 0)
    (coordinate_continuousOn hY 1)
    (((coordinate_continuousOn hY 0).pow 2).sub continuousOn_const |>.add
      ((coordinate_continuousOn hY 2).pow 2))
  · intro t ht
    exact stateArc_coordinate_hasDerivWithinAt hY ht 0
  · intro t ht
    exact stateArc_coordinate_hasDerivWithinAt hY ht 1
  · intro t ht
    have hd₀ := stateArc_coordinate_hasDerivWithinAt hY ht 0
    have hd₂ := stateArc_coordinate_hasDerivWithinAt hY ht 2
    change HasDerivWithinAt (fun s => Y s 0) (Y t 1) (Icc a b) t at hd₀
    change HasDerivWithinAt (fun s => Y s 2) (Y t 3) (Icc a b) t at hd₂
    exact ((hd₀.fun_pow 2).sub_const 1).fun_add (hd₂.fun_pow 2)
  · exact ⟨hψ, hv, hW⟩
  · intro t ht hψt hvt hWt
    change 0 ≤ Y t 1 ∧ 0 ≤ κ ^ 2 * Y t 0 * (Y t 0 ^ 2 - 1 + Y t 2 ^ 2) ∧
      0 ≤ 2 * Y t 0 ^ (2 - 1) * Y t 1 + 2 * Y t 2 ^ (2 - 1) * Y t 3
    refine ⟨hvt.le, mul_nonneg (mul_nonneg (sq_nonneg κ) hψt.le) hWt.le, ?_⟩
    obtain ⟨hAt, hAdt⟩ := hp t ⟨ht.1.le, ht.2.le⟩
    positivity

/-- Every actual left germ supplies an actual finite state arc below its
cutoff; no nonlinear equation is asserted beyond that cutoff. -/
theorem stateArc_of_leftGerm {κ X F G a b : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} (hg : CHMO.IsLeftGerm κ X α F G Ψ A) (hb : b ≤ X) :
    IsStateArc κ a b (CHMOIVP.state Ψ A) := by
  refine ⟨?_, fun t ht => (CHMO.state_hasDerivAt_of_leftGerm hg (ht.2.trans hb)).hasDerivWithinAt⟩
  have hc : Continuous (CHMOIVP.state Ψ A) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hg.psi_regular.continuous
    · exact (hg.psi_regular.of_le (by decide)).continuous_deriv_one
    · exact hg.gauge_regular.continuous
    · exact (hg.gauge_regular.of_le (by decide)).continuous_deriv_one
  exact hc.continuousOn

/-- Positive gauge leading coefficient gives a positive gauge pair at the
actual cutoff, by the leading limits and finite-arc propagation. -/
theorem gauge_positive_at_cutoff_of_leftGerm {κ X F G : ℝ} (α : Ioo (0 : ℝ) 2)
    {Ψ A : ℝ → ℝ} (hG : 0 < G) (hg : CHMO.IsLeftGerm κ X α F G Ψ A) :
    0 < A X ∧ 0 < deriv A X := by
  have h₁ : ∀ᶠ x : ℝ in atBot, 0 < A x / Real.exp x :=
    hg.gauge_leading.eventually (eventually_gt_nhds hG)
  have h₂ : ∀ᶠ x : ℝ in atBot, 0 < deriv A x / Real.exp x :=
    hg.gauge_derivative_leading.eventually (eventually_gt_nhds hG)
  have h₃ : ∀ᶠ x : ℝ in atBot, x ≤ X := Iic_mem_atBot X
  obtain ⟨a, ha₁, ha₂, haX⟩ := (h₁.and (h₂.and h₃)).exists
  have hAa : 0 < A a := (div_pos_iff_of_pos_right (Real.exp_pos a)).mp ha₁
  have hVa : 0 < deriv A a := (div_pos_iff_of_pos_right (Real.exp_pos a)).mp ha₂
  exact gauge_quadrant_of_stateArc (stateArc_of_leftGerm hg le_rfl) hAa hVa X ⟨haX, le_rfl⟩

end GiantVortex.CHMOFiniteStateArc

end
