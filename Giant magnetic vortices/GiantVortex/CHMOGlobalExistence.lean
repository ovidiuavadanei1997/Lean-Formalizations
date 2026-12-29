module

public import GiantVortex.CHMONonexitFinite
public import GiantVortex.CHMOGlobalGluing
public import GiantVortex.CHMOAffineNormal
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Actual global shooting witnesses and affine normalization

All profiles are jointly exhibited inside existence proofs. The finite
non-exit theorem supplies every original arc; global gluing proves their
compatibility and regularity. Endpoint and affine estimates are applied only
after that actual global solution has been constructed. No canonical source
solution is selected here, and uniqueness remains a separate obligation.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.CHMO

/-- The actual parameter outside both concrete exit sets produces a global
classical monotone left germ, with no global trajectory premise. -/
theorem exists_global_monotone_leftGerm (κ : ℝ)
    (hκ : 0 < κ) (hκ₂ : κ < Real.sqrt 2) :
    ∃ X G : ℝ, ∃ Ψ A : ℝ → ℝ,
      IsLeftGerm κ X (leftGermRate κ hκ hκ₂) (-1) G Ψ A ∧
      (∀ x, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
        deriv (deriv A) x = Ψ x ^ 2 * A x) ∧
      ∀ x, 0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧ 0 < A x ∧ 0 < deriv A x := by
  obtain ⟨G, hG, hminus, hplus⟩ :=
    CHMOShootingExits.exists_positive_parameter_outside_exits_sourceRange κ hκ hκ₂
  let M : ℝ := 2 * (G + 1)
  have hM : 0 < M := by dsimp only [M]; linarith only [hG]
  obtain ⟨X, _, hfamily⟩ := exists_negative_cutoff_leftGerms_sourceRange κ M hκ hκ₂ hM
  have hcoeff : max |(-1 : ℝ)| |G| ≤ M / 2 := by
    rw [abs_neg, abs_one, abs_of_pos hG]
    dsimp only [M]
    apply max_le <;> linarith only [hG]
  obtain ⟨Ψ, A, hg⟩ := hfamily (-1) G hcoeff
  obtain ⟨Y, hYX, _, htail⟩ :=
    CHMOFiniteStateArc.exists_left_strip_tail_of_leftGerm (leftGermRate κ hκ hκ₂) hG hg
  have hgy := CHMOFiniteEvent.leftGerm_restrict hg hYX.le
  have hseed := htail Y le_rfl
  have hfinite := fun T hT => CHMONonexitFinite.exists_finite_nonexit_arc
    (leftGermRate κ hκ hκ₂) hκ hG hgy hseed.1 hseed.2.1 hseed.2.2.1
    hminus hplus T hT
  obtain ⟨Ψg, Ag, hglobal, hode, _, _, hs⟩ :=
    CHMOGlobalGluing.exists_global_profiles_of_finite_arcs hgy htail hfinite
  exact ⟨Y, G, Ψg, Ag, hglobal, hode, hs⟩

/-- An actual CHMO pair with all four source endpoints and zero affine
intercept. The strict derivative bound follows from the actual gauge ODE
and its critical derivative limit; it is not a boundary condition. -/
theorem exists_normalized_chmo (κ : ℝ)
    (hκ : 0 < κ) (hκ₂ : κ < Real.sqrt 2) :
    ∃ Ψ A : ℝ → ℝ,
      ContDiff ℝ 2 Ψ ∧ ContDiff ℝ 2 A ∧
      (∀ x, deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
        deriv (deriv A) x = Ψ x ^ 2 * A x) ∧
      Tendsto Ψ atBot (𝓝 1) ∧ Tendsto A atBot (𝓝 0) ∧
      Tendsto Ψ atTop (𝓝 0) ∧
      Tendsto (deriv A) atTop (𝓝 (1 / Real.sqrt 2)) ∧
      Tendsto (fun x => A x - x / Real.sqrt 2) atTop (𝓝 0) ∧
      ∀ x, 0 < Ψ x ∧ Ψ x < 1 ∧ deriv Ψ x < 0 ∧ 0 < A x ∧
        0 < deriv A x ∧ deriv A x < 1 / Real.sqrt 2 := by
  obtain ⟨X, G, Ψ, A, hg, hode, hs⟩ := exists_global_monotone_leftGerm κ hκ hκ₂
  let α := leftGermRate κ hκ hκ₂
  obtain ⟨hψright, _, hpright⟩ :=
    normal_endpoints_of_global_monotone_leftGerm α hκ hg hode hs
  obtain ⟨c, hc⟩ := exists_affine_normal_intercept_of_global_monotone_leftGerm α hκ hg hode hs
  have hppos : ∀ x, 0 < deriv (deriv A) x := by
    intro x
    rw [(hode x).2]
    exact mul_pos (sq_pos_of_pos (hs x).1) (hs x).2.2.2.1
  have hpmono : StrictMono (deriv A) := strictMono_of_deriv_pos hppos
  have hpbound : ∀ x, deriv A x < 1 / Real.sqrt 2 := by
    intro x
    exact (hpmono (show x < x + 1 by linarith)).trans_le
      (hpmono.monotone.ge_of_tendsto hpright (x + 1))
  let t : ℝ := -Real.sqrt 2 * c
  have htbot : Tendsto (fun x : ℝ => x + t) atBot atBot :=
    tendsto_atBot_add_const_right atBot t tendsto_id
  have httop : Tendsto (fun x : ℝ => x + t) atTop atTop :=
    tendsto_atTop_add_const_right atTop t tendsto_id
  have haffine : Tendsto (fun x => translateProfile t A x - x / Real.sqrt 2)
      atTop (𝓝 0) := by
    have h := (hc.comp httop).add_const (t / Real.sqrt 2)
    have hzero : c + t / Real.sqrt 2 = 0 := by
      dsimp only [t]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      ring
    rw [hzero] at h
    convert h using 1
    funext x
    dsimp only [translateProfile, Function.comp_def]
    ring
  have hΨd := hg.psi_regular.differentiable (by norm_num)
  have hAd := hg.gauge_regular.differentiable (by norm_num)
  refine ⟨translateProfile t Ψ, translateProfile t A,
    contDiff_translateProfile t hg.psi_regular,
    contDiff_translateProfile t hg.gauge_regular, ?_,
    hg.psi_left.comp htbot, hg.gauge_left.comp htbot,
    hψright.comp httop, ?_, haffine, ?_⟩
  · intro x
    simpa only [second_deriv_translateProfile t hg.psi_regular,
      second_deriv_translateProfile t hg.gauge_regular, translateProfile] using hode (x + t)
  · have hd : deriv (translateProfile t A) = fun x => deriv A (x + t) :=
      funext (fun x => deriv_translateProfile t hAd x)
    rw [hd]
    exact hpright.comp httop
  · intro x
    simpa only [translateProfile, deriv_translateProfile t hΨd,
      deriv_translateProfile t hAd] using
      show 0 < Ψ (x + t) ∧ Ψ (x + t) < 1 ∧ deriv Ψ (x + t) < 0 ∧
        0 < A (x + t) ∧ 0 < deriv A (x + t) ∧ deriv A (x + t) < 1 / Real.sqrt 2 from
        ⟨(hs _).1, (hs _).2.1, (hs _).2.2.1, (hs _).2.2.2.1,
          (hs _).2.2.2.2, hpbound _⟩

end GiantVortex.CHMO

end
