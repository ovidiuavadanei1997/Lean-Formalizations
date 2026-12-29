module

public import GiantVortex.CHMOFiniteStateArc
public import GiantVortex.CHMOGermUniqueness
public import GiantVortex.CHMOGermTranslation
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Literal finite events attached to actual left germs

An event consists of a genuine left germ, a positive-duration original-field
state arc starting at its actual cutoff state, and a state in the given set.
The predicates include no sign, ordering, invariance, or continuation claim.
Finite paths have only the closed-interval regularity in `IsStateArc`.

Rebasing at an earlier supplied same-coefficient germ uses actual germ
uniqueness, the original germ segment, and literal finite-arc concatenation.
Common profile translation preserves the same finite path and event state.
The final constructor uses only local C¹ polynomial-field existence.
-/

public section

open Filter Set
open scoped Topology

namespace GiantVortex.CHMOFiniteEvent

open CHMO CHMOIVP CHMOFiniteStateArc

/-- A finite event starting at the literal Cauchy state of the supplied
profiles at their cutoff. No equation on the profiles is hidden here. -/
@[expose] def HasFiniteEventFrom (κ X : ℝ) (Ψ A : ℝ → ℝ)
    (O : Set (Fin 4 → ℝ)) : Prop :=
  ∃ T : ℝ, ∃ Y : ℝ → (Fin 4 → ℝ), 0 < T ∧ IsStateArc κ 0 T Y ∧
    Y 0 = state Ψ A X ∧ ∃ t ∈ Icc 0 T, Y t ∈ O

/-- A genuine left germ attached to an actual positive-duration finite
original-field path that reaches the given state set. -/
@[expose] def HasFiniteEvent (κ : ℝ) (α : Ioo (0 : ℝ) 2) (F G : ℝ)
    (O : Set (Fin 4 → ℝ)) : Prop :=
  ∃ X : ℝ, ∃ Ψ A : ℝ → ℝ,
    IsLeftGerm κ X α F G Ψ A ∧ HasFiniteEventFrom κ X Ψ A O

/-- Restricting the actual equation domain changes only the cutoff. All six
asymptotic limits remain those of the same supplied profiles. -/
theorem leftGerm_restrict {κ X X' F G : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} (hg : IsLeftGerm κ X α F G Ψ A) (hX : X' ≤ X) :
    IsLeftGerm κ X' α F G Ψ A :=
  { hg with equations := fun x hx => hg.equations x (hx.trans hX) }

/-- The supplied germ gives a literal actual state arc on every closed
finite interval ending before its cutoff. -/
theorem stateArc_of_leftGerm {κ X F G a b : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} (hg : IsLeftGerm κ X α F G Ψ A) (hb : b ≤ X) :
    IsStateArc κ a b (state Ψ A) := by
  refine ⟨?_, fun t ht =>
    (state_hasDerivAt_of_leftGerm hg (ht.2.trans hb)).hasDerivWithinAt⟩
  have hc : Continuous (state Ψ A) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hg.psi_regular.continuous
    · exact hg.psi_regular.differentiable_deriv_two.continuous
    · exact hg.gauge_regular.continuous
    · exact hg.gauge_regular.differentiable_deriv_two.continuous
  exact hc.continuousOn

/-- Complete Cauchy states agree on the closed germ overlap. Interior
profile equality gives derivative equality there, and continuity extends
both derivatives to the cutoff endpoint. -/
theorem leftGerm_states_eqOn_overlap {κ X₁ X₂ F G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) {Ψ₁ A₁ Ψ₂ A₂ : ℝ → ℝ}
    (h₁ : IsLeftGerm κ X₁ α F G Ψ₁ A₁) (h₂ : IsLeftGerm κ X₂ α F G Ψ₂ A₂) :
    EqOn (state Ψ₁ A₁) (state Ψ₂ A₂) (Iic (min X₁ X₂)) := by
  obtain ⟨hψ, hA⟩ := leftGerms_eqOn_overlap α hα h₁ h₂
  have hψopen : EqOn Ψ₁ Ψ₂ (Iio (min X₁ X₂)) :=
    hψ.mono (fun _ hx => hx.le)
  have hAopen : EqOn A₁ A₂ (Iio (min X₁ X₂)) :=
    hA.mono (fun _ hx => hx.le)
  have hdψ : EqOn (deriv Ψ₁) (deriv Ψ₂) (Iic (min X₁ X₂)) := by
    simpa only [closure_Iio] using (hψopen.deriv isOpen_Iio).closure
      h₁.psi_regular.differentiable_deriv_two.continuous
      h₂.psi_regular.differentiable_deriv_two.continuous
  have hdA : EqOn (deriv A₁) (deriv A₂) (Iic (min X₁ X₂)) := by
    simpa only [closure_Iio] using (hAopen.deriv isOpen_Iio).closure
      h₁.gauge_regular.differentiable_deriv_two.continuous
      h₂.gauge_regular.differentiable_deriv_two.continuous
  intro x hx
  funext i
  fin_cases i
  · exact hψ hx
  · exact hdψ hx
  · exact hA hx
  · exact hdA hx

/-- Every earlier supplied same-coefficient germ can serve as the base of
an existing finite event. The added initial segment is the actual old germ,
and the old finite arc is clock-translated and concatenated with it. -/
theorem finiteEventFrom_rebase {κ Xold Xnew F G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) {Ψold Aold Ψnew Anew : ℝ → ℝ}
    {O : Set (Fin 4 → ℝ)}
    (hold : IsLeftGerm κ Xold α F G Ψold Aold)
    (hnew : IsLeftGerm κ Xnew α F G Ψnew Anew) (hX : Xnew ≤ Xold)
    (hevent : HasFiniteEventFrom κ Xold Ψold Aold O) :
    HasFiniteEventFrom κ Xnew Ψnew Anew O := by
  have hmatch : state Ψold Aold Xnew = state Ψnew Anew Xnew :=
    leftGerm_states_eqOn_overlap α hα hold hnew (le_min hX le_rfl)
  obtain ⟨T, Y, hT, hY, hYzero, t, ht, htO⟩ := hevent
  rcases lt_or_eq_of_le hX with hXlt | hXeq
  · let d : ℝ := Xold - Xnew
    have hd : 0 < d := sub_pos.mpr hXlt
    let L : ℝ → (Fin 4 → ℝ) := fun s => state Ψold Aold (s + Xnew)
    let Z : ℝ → (Fin 4 → ℝ) := fun s => Y (s - d)
    have hL : IsStateArc κ 0 d L := by
      have h := stateArc_time_translate
        (stateArc_of_leftGerm (a := Xnew) (b := Xold) hold le_rfl) Xnew
      simpa only [sub_self] using h
    have hZ : IsStateArc κ d (d + T) Z := by
      have h := stateArc_time_translate hY (-d)
      simpa only [sub_neg_eq_add, zero_add, add_comm T d, Z, sub_eq_add_neg, neg_neg] using h
    have hjoin : L d = Z d := by
      dsimp only [L, Z, d]
      simpa only [sub_self, sub_add_cancel] using hYzero.symm
    let W : ℝ → (Fin 4 → ℝ) := fun s => if s ≤ d then L s else Z s
    have hW : IsStateArc κ 0 (d + T) W :=
      stateArc_concat hd (by linarith only [hT]) hL hZ hjoin
    have hWzero : W 0 = state Ψnew Anew Xnew := by
      dsimp only [W]
      rw [ite_eq_left hd.le]
      simpa only [L, zero_add] using hmatch
    have hWevent : W (d + t) = Y t := by
      by_cases htd : d + t ≤ d
      · have htzero : t = 0 := by linarith only [htd, ht.1]
        simp only [W, htzero, add_zero, ite_eq_left le_rfl]
        exact hjoin.trans (by simp only [Z, sub_self])
      · simp only [W, ite_eq_right htd, Z]
        congr 1
        ring
    refine ⟨d + T, W, by linarith only [hd, hT], hW, hWzero,
      d + t, ⟨by linarith only [hd, ht.1], by linarith only [ht.2]⟩, ?_⟩
    rwa [hWevent]
  · subst Xold
    exact ⟨T, Y, hT, hY, hYzero.trans hmatch, t, ht, htO⟩

/-- A finite event with its exhibited old germ admits any supplied earlier
same-coefficient germ as its exhibited new base. -/
theorem hasFiniteEvent_of_rebase {κ Xold Xnew F G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) {Ψold Aold Ψnew Anew : ℝ → ℝ}
    {O : Set (Fin 4 → ℝ)}
    (hold : IsLeftGerm κ Xold α F G Ψold Aold)
    (hnew : IsLeftGerm κ Xnew α F G Ψnew Anew) (hX : Xnew ≤ Xold)
    (hevent : HasFiniteEventFrom κ Xold Ψold Aold O) :
    HasFiniteEvent κ α F G O :=
  ⟨Xnew, Ψnew, Anew, hnew, finiteEventFrom_rebase α hα hold hnew hX hevent⟩

/-- Common translation preserves the complete actual Cauchy state with
the same clock shift; derivative components use the chain rule. -/
theorem state_translateProfile (s : ℝ) {Ψ A : ℝ → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A) (x : ℝ) :
    state (translateProfile s Ψ) (translateProfile s A) x = state Ψ A (x + s) := by
  funext i
  fin_cases i
  · rfl
  · exact deriv_translateProfile s (hΨ.differentiable (by decide)) x
  · rfl
  · exact deriv_translateProfile s (hA.differentiable (by decide)) x

/-- The finite path and event state are unchanged by actual common
translation of its attached germ. -/
theorem finiteEventFrom_translate {κ X F G : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} {O : Set (Fin 4 → ℝ)}
    (hg : IsLeftGerm κ X α F G Ψ A)
    (hevent : HasFiniteEventFrom κ X Ψ A O) (s : ℝ) :
    HasFiniteEventFrom κ (X - s) (translateProfile s Ψ) (translateProfile s A) O := by
  obtain ⟨T, Y, hT, hY, hzero, ht⟩ := hevent
  refine ⟨T, Y, hT, hY, ?_, ht⟩
  rw [state_translateProfile s hg.psi_regular hg.gauge_regular, sub_add_cancel]
  exact hzero

/-- Covariance of the actual finite-event predicate under the source's
common profile translation, with the two literal coefficient weights. -/
theorem HasFiniteEvent.translate {κ F G : ℝ} {α : Ioo (0 : ℝ) 2}
    {O : Set (Fin 4 → ℝ)} (hevent : HasFiniteEvent κ α F G O) (s : ℝ) :
    HasFiniteEvent κ α (F * Real.exp ((α : ℝ) * s)) (G * Real.exp s) O := by
  obtain ⟨X, Ψ, A, hg, he⟩ := hevent
  exact ⟨X - s, translateProfile s Ψ, translateProfile s A,
    hg.translate s, finiteEventFrom_translate hg he s⟩

/-- The actual negative-scalar normalization translates the same witness;
it neither selects a new physical path nor assumes any exit property. -/
theorem HasFiniteEvent.normalize_negative_scalar {κ F G : ℝ} {α : Ioo (0 : ℝ) 2}
    {O : Set (Fin 4 → ℝ)} (hevent : HasFiniteEvent κ α F G O) (hF : F < 0) :
    HasFiniteEvent κ α (-1) (G * Real.exp (normalizingTranslation α F)) O := by
  simpa only [normalizingTranslation_coefficient α hF] using
    hevent.translate (normalizingTranslation α F)

/-- Local C¹ polynomial-field existence gives a positive-duration actual
original-field state arc from every initial state. No global existence is
asserted, and no cutoff-removal premise is used. -/
theorem exists_short_stateArc (κ : ℝ) (z : Fin 4 → ℝ) :
    ∃ T > (0 : ℝ), ∃ Y : ℝ → (Fin 4 → ℝ), IsStateArc κ 0 T Y ∧ Y 0 = z := by
  obtain ⟨Y, hzero, ε, hε, hd⟩ :=
    ((contDiff_vectorField κ).contDiffAt (x := z)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hsub : Icc (0 : ℝ) (ε / 2) ⊆ Ioo (0 - ε) (0 + ε) := by
    intro t ht
    constructor <;> linarith only [hε, ht.1, ht.2]
  refine ⟨ε / 2, by linarith only [hε], Y, ⟨?_, ?_⟩, hzero⟩
  · exact fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (hsub ht)).hasDerivWithinAt

/-- A supplied germ whose actual cutoff state lies in the event set
already has a finite event: local existence supplies positive duration,
and the state at time zero witnesses the event. -/
theorem finiteEventFrom_of_cutoff_mem {κ X : ℝ} {Ψ A : ℝ → ℝ}
    {O : Set (Fin 4 → ℝ)} (hO : state Ψ A X ∈ O) :
    HasFiniteEventFrom κ X Ψ A O := by
  obtain ⟨T, hT, Y, hY, hzero⟩ := exists_short_stateArc κ (state Ψ A X)
  refine ⟨T, Y, hT, hY, hzero, 0, ⟨le_rfl, hT.le⟩, ?_⟩
  rwa [hzero]

/-- An actual germ with a cutoff event yields the complete literal event
witness, without any sign or ordering premise beyond membership itself. -/
theorem hasFiniteEvent_of_cutoff_mem {κ X F G : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} {O : Set (Fin 4 → ℝ)}
    (hg : IsLeftGerm κ X α F G Ψ A) (hO : state Ψ A X ∈ O) :
    HasFiniteEvent κ α F G O :=
  ⟨X, Ψ, A, hg, finiteEventFrom_of_cutoff_mem hO⟩

end GiantVortex.CHMOFiniteEvent

end
