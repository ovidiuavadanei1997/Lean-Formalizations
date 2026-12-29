module

public import GiantVortex.CHMOFiniteEvent
public import GiantVortex.CHMOShootingFamily
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Openness of literal finite CHMO events

The stability theorem constructs actual original-field finite arcs near an
actual reference arc. A ball containing the compact reference image gives
a literal clamp radius with a strict unit margin. The genuinely constructed
clamped flow and its proved global Lipschitz bound give a Grönwall estimate.
An explicit sufficiently small initial radius keeps the entire new path
inside that margin, so the equation is the original cubic equation at every
point of the closed interval, including both endpoints.

The coefficient-plane result uses the actual earlier-cutoff germ family and
its proved four-coordinate Cauchy-data estimate. No uniform tail signs,
first-exit assertion, or supplied continuity-of-solutions premise is used.
-/

public section

open Set Filter Metric
open scoped Topology NNReal

namespace GiantVortex.CHMOFiniteEventOpen

open CHMO CHMOIVP CHMOFiniteStateArc CHMOFiniteEvent CHMOClampedFlow

/-- Actual finite-arc stability, with a constructed exponential bound and
an arbitrary prescribed strict tube. Both the common Lipschitz constant and
the initial radius are produced from the actual reference arc. -/
theorem exists_stateArc_tube {κ T : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hT : 0 < T) (hY : IsStateArc κ 0 T Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ≥0, ∃ δ > (0 : ℝ), ∀ z : Fin 4 → ℝ, dist z (Y 0) < δ →
      ∃ Z : ℝ → (Fin 4 → ℝ), IsStateArc κ 0 T Z ∧ Z 0 = z ∧
        ∀ t ∈ Icc 0 T,
          dist (Z t) (Y t) ≤ dist z (Y 0) * Real.exp ((K : ℝ) * t) ∧
            dist (Z t) (Y t) < ε := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hY.1
  let M : ℝ := max 0 C
  have hM0 : 0 ≤ M := le_max_left _ _
  have hM : ∀ t ∈ Icc 0 T, ‖Y t‖ ≤ M :=
    fun t ht => (hC t ht).trans (le_max_right _ _)
  let R : ℝ≥0 := ⟨M + 1, by linarith only [hM0]⟩
  let K : ℝ≥0 := lipschitzConstant κ R
  let B : ℝ := min 1 ε
  have hB : 0 < B := lt_min (by norm_num) hε
  let E : ℝ := Real.exp ((K : ℝ) * T)
  let e : ℝ := Real.exp (-((K : ℝ) * T))
  have hE : 0 < E := Real.exp_pos _
  have he : 0 < e := Real.exp_pos _
  have heE : e * E = 1 := by
    dsimp only [e, E]
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let δ : ℝ := min 1 (B * e / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδE : δ * E ≤ B / 2 := by
    calc
      δ * E ≤ (B * e / 2) * E :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hE.le
      _ = B * (e * E) / 2 := by ring
      _ = B / 2 := by rw [heE, mul_one]
  let T' : ℝ≥0 := ⟨T, hT.le⟩
  obtain ⟨φ, hφ, hφcont⟩ := exists_finite_flow κ R T' 1 (Y 0)
  have hsub : Icc (0 : ℝ) T ⊆ Icc (-(T' : ℝ)) (T' : ℝ) := by
    intro t ht
    exact ⟨by change -T ≤ t; linarith only [hT, ht.1], ht.2⟩
  have hYclamp : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt Y (clampedField κ R (Y t)) (Icc 0 T) t := by
    intro t ht
    rw [clampedField_eq_original_of_norm_le κ R (Y t)
      ((hM t ht).trans (by change M ≤ M + 1; linarith))]
    exact hY.2 t ht
  refine ⟨K, δ, hδ, ?_⟩
  intro z hz
  have hzball : z ∈ closedBall (Y 0) (1 : ℝ) :=
    (hz.trans_le (min_le_left _ _)).le
  obtain ⟨hzero, hderiv⟩ := hφ z hzball
  let Z : ℝ → (Fin 4 → ℝ) := fun t => φ (z, t)
  have hcont : ContinuousOn Z (Icc 0 T) :=
    hφcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hzball, hsub ht⟩)
  have hd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt Z (clampedField κ R (Z t)) (Icc 0 T) t :=
    fun t ht => (hderiv t (hsub ht)).mono hsub
  have hdist : ∀ t ∈ Icc 0 T,
      dist (Z t) (Y t) ≤ dist z (Y 0) * Real.exp ((K : ℝ) * t) := by
    have h := dist_le_of_trajectories_ODE
      (v := fun _ => clampedField κ R) (K := K) (δ := dist z (Y 0))
      (fun _ => lipschitzWith_clampedField κ R) hcont
      (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) hY.1
      (fun t ht => (hYclamp t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (by simpa only [Z, hzero] using (le_rfl : dist z (Y 0) ≤ dist z (Y 0)))
    simpa only [sub_zero] using h
  have hsmall : ∀ t ∈ Icc 0 T, dist (Z t) (Y t) < B := by
    intro t ht
    have hexp : Real.exp ((K : ℝ) * t) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
    have hbound := (hdist t ht).trans
      (mul_le_mul_of_nonneg_left hexp (dist_nonneg : 0 ≤ dist z (Y 0)))
    have hstrict : dist z (Y 0) * E < δ * E := mul_lt_mul_of_pos_right hz hE
    have hhalf : dist (Z t) (Y t) < B / 2 := hbound.trans_lt (hstrict.trans_le hδE)
    exact hhalf.trans_le (by linarith only [hB])
  have hinside : ∀ t ∈ Icc 0 T, ‖Z t‖ < (R : ℝ) := by
    intro t ht
    have hb : Z t ∈ ball (Y t) 1 := (hsmall t ht).trans_le (min_le_left _ _)
    have hn := norm_lt_of_mem_ball hb
    apply hn.trans_le
    change ‖Y t‖ + 1 ≤ M + 1
    linarith only [hM t ht]
  refine ⟨Z, ⟨hcont, ?_⟩, hzero, ?_⟩
  · intro t ht
    have h := hd t ht
    rw [clampedField_eq_original_of_norm_le κ R (Z t) (hinside t ht).le] at h
    exact h
  · intro t ht
    exact ⟨hdist t ht, (hsmall t ht).trans_le (min_le_right _ _)⟩

/-- A strict event in an open state set persists at the same finite time
for all sufficiently nearby initial states, along actual original arcs. -/
theorem exists_stateArc_event_radius {κ T t : ℝ} {Y : ℝ → (Fin 4 → ℝ)}
    (hT : 0 < T) (hY : IsStateArc κ 0 T Y) {O : Set (Fin 4 → ℝ)}
    (hO : IsOpen O) (ht : t ∈ Icc 0 T) (hYO : Y t ∈ O) :
    ∃ δ > (0 : ℝ), ∀ z : Fin 4 → ℝ, dist z (Y 0) < δ →
      ∃ Z : ℝ → (Fin 4 → ℝ), IsStateArc κ 0 T Z ∧ Z 0 = z ∧ Z t ∈ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (Y t) hYO
  obtain ⟨_, δ, hδ, hnear⟩ := exists_stateArc_tube hT hY hε
  refine ⟨δ, hδ, fun z hz => ?_⟩
  obtain ⟨Z, hZ, hzero, hdist⟩ := hnear z hz
  exact ⟨Z, hZ, hzero, hball (hdist t ht).2⟩

private theorem norm_state_sub_le_max4 (Ψ A Φ B : ℝ → ℝ) (X : ℝ) :
    ‖state Ψ A X - state Φ B X‖ ≤
      max (max |Ψ X - Φ X| |deriv Ψ X - deriv Φ X|)
        (max |A X - B X| |deriv A X - deriv B X|) := by
  let Q := max (max |Ψ X - Φ X| |deriv Ψ X - deriv Φ X|)
    (max |A X - B X| |deriv A X - deriv B X|)
  have hQ : 0 ≤ Q :=
    (abs_nonneg (Ψ X - Φ X)).trans ((le_max_left _ _).trans (le_max_left _ _))
  apply (pi_norm_le_iff_of_nonneg hQ).mpr
  intro i
  fin_cases i
  · change ‖Ψ X - Φ X‖ ≤ Q
    rw [Real.norm_eq_abs]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · change ‖deriv Ψ X - deriv Φ X‖ ≤ Q
    rw [Real.norm_eq_abs]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · change ‖A X - B X‖ ≤ Q
    rw [Real.norm_eq_abs]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · change ‖deriv A X - deriv B X‖ ≤ Q
    rw [Real.norm_eq_abs]
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- The complete coefficient-plane finite-event set is open. Its germs
are constructed at an actual common earlier cutoff; the four-coordinate
parameter bound and the original-arc event radius supply the neighborhood. -/
theorem isOpen_hasFiniteEvent (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) (O : Set (Fin 4 → ℝ)) (hO : IsOpen O) :
    IsOpen {p : ℝ × ℝ | HasFiniteEvent κ α p.1 p.2 O} := by
  apply Metric.isOpen_iff.mpr
  intro p hp
  obtain ⟨Xold, Ψold, Aold, hold, hevent⟩ := hp
  let M : ℝ := 2 * (‖p‖ + 1)
  have hM : 0 < M := by dsimp only [M]; positivity
  obtain ⟨X, hX, Ψ, A, hg, hparameter⟩ :=
    exists_cutoff_before_lipschitz_leftGerms κ M α hα hM Xold
  let P := {q : ℝ × ℝ // max |q.1| |q.2| ≤ M / 2}
  have hpnorm : max |p.1| |p.2| = ‖p‖ := by
    simp only [Prod.norm_def, Real.norm_eq_abs]
  have hpbox : max |p.1| |p.2| ≤ M / 2 := by
    rw [hpnorm]
    dsimp only [M]
    linarith
  let p₀ : P := ⟨p, hpbox⟩
  have hbase : HasFiniteEventFrom κ X (Ψ p₀) (A p₀) O :=
    finiteEventFrom_rebase α hα hold (hg p₀)
      (hX.le.trans (min_le_left _ _)) hevent
  obtain ⟨T, Y, hT, hY, hzero, t, ht, hYO⟩ := hbase
  obtain ⟨δ, hδ, hnear⟩ := exists_stateArc_event_radius hT hY hO ht hYO
  let C : ℝ := cauchyDataLipschitzBound κ M X α
  have hC : 0 ≤ C := cauchyDataLipschitzBound_nonneg κ M X α
  have hC1 : 0 < C + 1 := by linarith only [hC]
  let η : ℝ := min 1 (δ / (C + 1))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hδ hC1)
  refine ⟨η, hη, ?_⟩
  intro q hq
  change dist q p < η at hq
  have hq1 : dist q p < 1 := hq.trans_le (min_le_left _ _)
  have hqδ : dist q p < δ / (C + 1) := hq.trans_le (min_le_right _ _)
  have hqbox : max |q.1| |q.2| ≤ M / 2 := by
    have hqnorm : max |q.1| |q.2| = ‖q‖ := by
      simp only [Prod.norm_def, Real.norm_eq_abs]
    rw [hqnorm]
    have hn := norm_le_norm_add_const_of_dist_le (le_rfl : dist q p ≤ dist q p)
    dsimp only [M]
    linarith
  let q₀ : P := ⟨q, hqbox⟩
  have hstate : dist (state (Ψ q₀) (A q₀) X) (state (Ψ p₀) (A p₀) X) ≤
      C * dist q p := by
    rw [dist_eq_norm]
    calc
      _ ≤ max (max |Ψ q₀ X - Ψ p₀ X| |deriv (Ψ q₀) X - deriv (Ψ p₀) X|)
          (max |A q₀ X - A p₀ X| |deriv (A q₀) X - deriv (A p₀) X|) :=
        norm_state_sub_le_max4 _ _ _ _ _
      _ ≤ C * max |q.1 - p.1| |q.2 - p.2| := hparameter q₀ p₀
      _ = C * ‖q - p‖ := by
        simp only [Prod.norm_def, Real.norm_eq_abs]
        rfl
  have hinit : dist (state (Ψ q₀) (A q₀) X) (Y 0) < δ := by
    rw [hzero]
    apply hstate.trans_lt
    have hm : dist q p * (C + 1) < δ := (lt_div_iff₀ hC1).mp hqδ
    have hle : C * dist q p ≤ (C + 1) * dist q p :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    exact hle.trans_lt (by simpa only [mul_comm] using hm)
  obtain ⟨Z, hZ, hZzero, hZO⟩ := hnear (state (Ψ q₀) (A q₀) X) hinit
  exact ⟨X, Ψ q₀, A q₀, hg q₀, T, Z, hT, hZ, hZzero, t, ht, hZO⟩

end GiantVortex.CHMOFiniteEventOpen

end
