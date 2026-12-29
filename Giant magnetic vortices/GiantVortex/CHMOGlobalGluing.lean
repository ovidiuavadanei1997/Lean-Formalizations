module

public import GiantVortex.CHMOArcNegativeNonreturn
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gluing actual finite CHMO arcs to one global classical pair

Finite arcs with a common complete initial state agree on overlaps by the
proved finite uniqueness theorem. Choice is confined to the existential
construction below. Local comparison with one actual attached finite prefix
gives a global state derivative, including at the joining time. Global C²
profiles then follow from the continuous polynomial state field.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace GiantVortex.CHMOGlobalGluing

open CHMOFiniteStateArc

private theorem finite_arcs_eq_at {κ T S t : ℝ} {Y Z : ℝ → (Fin 4 → ℝ)}
    (hY : IsStateArc κ 0 T Y) (hZ : IsStateArc κ 0 S Z) (hinit : Y 0 = Z 0)
    (ht : 0 ≤ t) (htT : t ≤ T) (htS : t ≤ S) : Y t = Z t := by
  have hsubY : Icc (0 : ℝ) t ⊆ Icc 0 T := fun _ hu => ⟨hu.1, hu.2.trans htT⟩
  have hsubZ : Icc (0 : ℝ) t ⊆ Icc 0 S := fun _ hu => ⟨hu.1, hu.2.trans htS⟩
  exact stateArc_unique κ 0 t 0 Y Z ⟨le_rfl, ht⟩
    (stateArc_restrict hY hsubY) (stateArc_restrict hZ hsubZ) hinit ⟨ht, le_rfl⟩

/-- Actual finite original-field arcs for every positive duration glue to
one global state curve. Overlap compatibility is proved, rather than assumed. -/
theorem exists_global_state_of_finite_arcs {κ X F G : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} (hg : CHMO.IsLeftGerm κ X α F G Ψ A)
    (htail : ∀ x ≤ X,
      0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧ 0 < A x ∧ 0 < deriv A x)
    (hfinite : ∀ T : ℝ, 0 < T → ∃ Y : ℝ → (Fin 4 → ℝ),
      IsStateArc κ 0 T Y ∧ Y 0 = CHMOIVP.state Ψ A X ∧
        ∀ t ∈ Icc 0 T,
          0 < Y t 0 ∧ Y t 0 < 1 ∧ Y t 1 < 0 ∧ 0 < Y t 2 ∧ 0 < Y t 3) :
    ∃ W : ℝ → (Fin 4 → ℝ),
      (∀ x, HasDerivAt W (CHMOIVP.vectorField κ (W x)) x) ∧
      EqOn W (CHMOIVP.state Ψ A) (Iic X) ∧
      ∀ x, 0 < W x 0 ∧ W x 0 < 1 ∧ W x 1 < 0 ∧ 0 < W x 2 ∧ 0 < W x 3 := by
  classical
  have hpos (u : ℝ) : 0 < |u| + 1 := by positivity
  choose Y hY hinit hsign using (fun u : ℝ => hfinite (|u| + 1) (hpos u))
  let V : ℝ → (Fin 4 → ℝ) := fun u =>
    if u ≤ 0 then CHMOIVP.state Ψ A (u + X) else Y u u
  have hVleft {u : ℝ} (hu : u ≤ 0) : V u = CHMOIVP.state Ψ A (u + X) :=
    ite_eq_left hu
  have hVd (u : ℝ) : HasDerivAt V (CHMOIVP.vectorField κ (V u)) u := by
    let a : ℝ := -|u| - 1
    let b : ℝ := |u| + 1
    let H : ℝ → (Fin 4 → ℝ) := attachedHistory X Ψ A (Y u)
    have ha : a < 0 := by dsimp only [a]; linarith only [abs_nonneg u]
    have hH : IsStateArc κ a b H := stateArc_attachedHistory hg (hY u) (hinit u) ha (hpos u)
    have hua : a < u := by dsimp only [a]; linarith only [neg_abs_le u]
    have hub : u < b := by dsimp only [b]; linarith only [le_abs_self u]
    have heq : ∀ w ∈ Icc a b, V w = H w := by
      intro w hw
      by_cases hwzero : w ≤ 0
      · simp only [V, H, attachedHistory, ite_eq_left hwzero]
      · have hwpos : 0 < w := lt_of_not_ge hwzero
        have hwbound : w ≤ |w| + 1 := by linarith only [le_abs_self w]
        have heqY := finite_arcs_eq_at (hY w) (hY u)
          ((hinit w).trans (hinit u).symm) hwpos.le hwbound hw.2
        simpa only [V, H, attachedHistory, ite_eq_right hwzero] using heqY
    have hdomain : ∀ᶠ w : ℝ in 𝓝 u, w ∈ Icc a b := Icc_mem_nhds hua hub
    have hnear : V =ᶠ[𝓝 u] H := hdomain.mono fun w hw => heq w hw
    have hd := (hH.2 u ⟨hua.le, hub.le⟩).hasDerivAt (Icc_mem_nhds hua hub)
    rw [heq u ⟨hua.le, hub.le⟩]
    exact hd.congr_of_eventuallyEq hnear
  have hVsign (u : ℝ) :
      0 < V u 0 ∧ V u 0 < 1 ∧ V u 1 < 0 ∧ 0 < V u 2 ∧ 0 < V u 3 := by
    by_cases hu : u ≤ 0
    · rw [hVleft hu]
      exact htail (u + X) (by linarith only [hu])
    · simp only [V, ite_eq_right hu]
      exact hsign u u ⟨(lt_of_not_ge hu).le, by linarith only [le_abs_self u]⟩
  let W : ℝ → (Fin 4 → ℝ) := fun x => V (x - X)
  refine ⟨W, ?_, ?_, fun x => hVsign (x - X)⟩
  · intro x
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hVd (x - X)).scomp x ((hasDerivAt_id x).sub_const X)
  · intro x hx
    change V (x - X) = CHMOIVP.state Ψ A x
    rw [hVleft (sub_nonpos.mpr hx), sub_add_cancel]

/-- A global integral curve of the actual polynomial state field supplies
C² scalar and gauge profiles with the exact velocity coordinates and ODEs. -/
theorem profiles_regular_of_global_state {κ : ℝ} {W : ℝ → (Fin 4 → ℝ)}
    (hW : ∀ x, HasDerivAt W (CHMOIVP.vectorField κ (W x)) x) :
    ContDiff ℝ 2 (fun x => W x 0) ∧ ContDiff ℝ 2 (fun x => W x 2) ∧
      (∀ x, deriv (fun t => W t 0) x = W x 1 ∧ deriv (fun t => W t 2) x = W x 3) ∧
      ∀ x, deriv (deriv (fun t => W t 0)) x = κ ^ 2 * W x 0 * (W x 0 ^ 2 - 1 + W x 2 ^ 2) ∧
        deriv (deriv (fun t => W t 2)) x = W x 0 ^ 2 * W x 2 := by
  have hcont : Continuous W := continuous_iff_continuousAt.mpr fun x => (hW x).continuousAt
  have hd : deriv W = fun x => CHMOIVP.vectorField κ (W x) := funext fun x => (hW x).deriv
  have hC1 : ContDiff ℝ 1 W := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hW x).differentiableAt, by
      rw [hd]
      exact (CHMOIVP.contDiff_vectorField κ).continuous.comp hcont⟩
  have hcoord (i : Fin 4) (x : ℝ) := hasDerivAt_pi.mp (hW x) i
  have hψderiv : deriv (fun x => W x 0) = fun x => W x 1 :=
    funext fun x => (hcoord 0 x).deriv
  have hAderiv : deriv (fun x => W x 2) = fun x => W x 3 :=
    funext fun x => (hcoord 2 x).deriv
  have hψC2 : ContDiff ℝ 2 (fun x => W x 0) := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (hcoord 0 x).differentiableAt, by simp, ?_⟩
    rw [hψderiv]
    exact contDiff_pi.mp hC1 1
  have hAC2 : ContDiff ℝ 2 (fun x => W x 2) := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (hcoord 2 x).differentiableAt, by simp, ?_⟩
    rw [hAderiv]
    exact contDiff_pi.mp hC1 3
  refine ⟨hψC2, hAC2, fun x => ⟨congrFun hψderiv x, congrFun hAderiv x⟩, ?_⟩
  intro x
  rw [hψderiv, hAderiv]
  exact ⟨(hcoord 1 x).deriv, (hcoord 3 x).deriv⟩

/-- The actual finite arcs and supplied genuine left tail produce one
global C² pair with the same germ coefficients, literal equations, exact
left-half-line agreement, and global strict strip and gauge signs. -/
theorem exists_global_profiles_of_finite_arcs {κ X F G : ℝ} {α : Ioo (0 : ℝ) 2}
    {Ψ A : ℝ → ℝ} (hg : CHMO.IsLeftGerm κ X α F G Ψ A)
    (htail : ∀ x ≤ X,
      0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧ 0 < A x ∧ 0 < deriv A x)
    (hfinite : ∀ T : ℝ, 0 < T → ∃ Y : ℝ → (Fin 4 → ℝ),
      IsStateArc κ 0 T Y ∧ Y 0 = CHMOIVP.state Ψ A X ∧
        ∀ t ∈ Icc 0 T,
          0 < Y t 0 ∧ Y t 0 < 1 ∧ Y t 1 < 0 ∧ 0 < Y t 2 ∧ 0 < Y t 3) :
    ∃ Ψg Ag : ℝ → ℝ, CHMO.IsLeftGerm κ X α F G Ψg Ag ∧
      (∀ x, deriv (deriv Ψg) x = κ ^ 2 * Ψg x * (Ψg x ^ 2 - 1 + Ag x ^ 2) ∧
        deriv (deriv Ag) x = Ψg x ^ 2 * Ag x) ∧
      EqOn Ψg Ψ (Iic X) ∧ EqOn Ag A (Iic X) ∧
      ∀ x, 0 < Ψg x ∧ Ψg x < 1 ∧ deriv Ψg x < 0 ∧ 0 < Ag x ∧ 0 < deriv Ag x := by
  obtain ⟨W, hWd, hWeq, hWsign⟩ := exists_global_state_of_finite_arcs hg htail hfinite
  obtain ⟨hψC2, hAC2, hderivs, hode⟩ := profiles_regular_of_global_state hWd
  let Ψg : ℝ → ℝ := fun x => W x 0
  let Ag : ℝ → ℝ := fun x => W x 2
  have hψeq : EqOn Ψg Ψ (Iic X) := by
    intro x hx
    exact congrArg (fun z : Fin 4 → ℝ => z 0) (hWeq hx)
  have hAeq : EqOn Ag A (Iic X) := by
    intro x hx
    exact congrArg (fun z : Fin 4 → ℝ => z 2) (hWeq hx)
  have htimes : ∀ᶠ x : ℝ in atBot, x ≤ X := Iic_mem_atBot X
  have hψevent : Ψg =ᶠ[atBot] Ψ := htimes.mono fun x hx => hψeq hx
  have hAevent : Ag =ᶠ[atBot] A := htimes.mono fun x hx => hAeq hx
  have hvEvent : deriv Ψg =ᶠ[atBot] deriv Ψ := by
    filter_upwards [htimes] with x hx
    rw [(hderivs x).1]
    exact congrArg (fun z : Fin 4 → ℝ => z 1) (hWeq hx)
  have hpEvent : deriv Ag =ᶠ[atBot] deriv A := by
    filter_upwards [htimes] with x hx
    rw [(hderivs x).2]
    exact congrArg (fun z : Fin 4 → ℝ => z 3) (hWeq hx)
  have hgg : CHMO.IsLeftGerm κ X α F G Ψg Ag := {
    psi_regular := hψC2
    gauge_regular := hAC2
    equations := fun x _ => hode x
    psi_left := (tendsto_congr' hψevent).mpr hg.psi_left
    gauge_left := (tendsto_congr' hAevent).mpr hg.gauge_left
    scalar_leading := by
      apply (tendsto_congr' ?_).mpr hg.scalar_leading
      filter_upwards [hψevent] with x hx
      rw [hx]
    scalar_derivative_leading := by
      apply (tendsto_congr' ?_).mpr hg.scalar_derivative_leading
      filter_upwards [hvEvent] with x hx
      rw [hx]
    gauge_leading := by
      apply (tendsto_congr' ?_).mpr hg.gauge_leading
      filter_upwards [hAevent] with x hx
      rw [hx]
    gauge_derivative_leading := by
      apply (tendsto_congr' ?_).mpr hg.gauge_derivative_leading
      filter_upwards [hpEvent] with x hx
      rw [hx] }
  refine ⟨Ψg, Ag, hgg, hode, hψeq, hAeq, ?_⟩
  intro x
  change 0 < W x 0 ∧ W x 0 < 1 ∧ deriv (fun t => W t 0) x < 0 ∧
    0 < W x 2 ∧ 0 < deriv (fun t => W t 2) x
  rw [(hderivs x).1, (hderivs x).2]
  exact hWsign x

end GiantVortex.CHMOGlobalGluing

end
