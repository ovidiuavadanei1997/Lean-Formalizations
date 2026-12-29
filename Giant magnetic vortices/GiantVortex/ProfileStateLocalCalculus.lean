module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases

/-! Local calculus for the literal value/velocity state of two real profiles.
Clamping is used only to form continuous auxiliary curves on expanding domains. -/

public section
open Set
namespace GiantVortex.ProfileStateCalculus

theorem hasDerivAt_pair_state {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    HasDerivAt (fun y => (![f y, deriv f y, g y, deriv g y] : Fin 4 → ℝ))
      ![deriv f x, deriv (deriv f) x, deriv g x, deriv (deriv g) x] x := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt f (deriv f x) x
    exact (hf.differentiableAt (by norm_num)).hasDerivAt
  · change HasDerivAt (deriv f) (deriv (deriv f) x) x
    exact ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  · change HasDerivAt g (deriv g x) x
    exact (hg.differentiableAt (by norm_num)).hasDerivAt
  · change HasDerivAt (deriv g) (deriv (deriv g) x) x
    exact ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt

theorem continuous_pair_state_clamp {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi a)) (hg : ContDiffOn ℝ 2 g (Ioi a)) (hab : a < b) :
    Continuous (fun y =>
      (![f (max y b), deriv f (max y b), g (max y b), deriv g (max y b)] : Fin 4 → ℝ)) := by
  have hstate : ContinuousOn (fun y => (![f y, deriv f y, g y, deriv g y] : Fin 4 → ℝ)) (Ioi a) :=
    fun y hy => (hasDerivAt_pair_state (hf.contDiffAt (Ioi_mem_nhds hy))
      (hg.contDiffAt (Ioi_mem_nhds hy))).continuousAt.continuousWithinAt
  exact hstate.comp_continuous (continuous_id.max continuous_const)
    (fun y => hab.trans_le (le_max_right y b))

theorem pair_state_window_bounds {f g : ℝ → ℝ} {a b C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 f x)
    (hg : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 g x)
    (hjets : ∀ x ∈ Icc a b,
      |f x| ≤ C ∧ |g x| ≤ C ∧ |deriv f x| ≤ C ∧ |deriv g x| ≤ C ∧
        |deriv (deriv f) x| ≤ C ∧ |deriv (deriv g) x| ≤ C) :
    (∀ x ∈ Icc a b, ‖(![f x, deriv f x, g x, deriv g x] : Fin 4 → ℝ)‖ ≤ C) ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      ‖(![f y, deriv f y, g y, deriv g y] : Fin 4 → ℝ) -
        ![f x, deriv f x, g x, deriv g x]‖ ≤ C * ‖y - x‖ := by
  let W : ℝ → Fin 4 → ℝ := fun x => ![f x, deriv f x, g x, deriv g x]
  have hD : ∀ x ∈ Icc a b, HasDerivAt W
      ![deriv f x, deriv (deriv f) x, deriv g x, deriv (deriv g) x] x :=
    fun x hx => hasDerivAt_pair_state (hf x hx) (hg x hx)
  have hvalue : ∀ x ∈ Icc a b, ‖W x‖ ≤ C := by
    intro x hx
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact (hjets x hx).1
    · exact (hjets x hx).2.2.1
    · exact (hjets x hx).2.1
    · exact (hjets x hx).2.2.2.1
  have hderiv : ∀ x ∈ Icc a b, ‖deriv W x‖ ≤ C := by
    intro x hx
    rw [(hD x hx).deriv]
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact (hjets x hx).2.2.1
    · exact (hjets x hx).2.2.2.2.1
    · exact (hjets x hx).2.2.2.1
    · exact (hjets x hx).2.2.2.2.2
  refine ⟨hvalue, ?_⟩
  intro x hx y hy
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hD z hz).differentiableAt) hderiv (convex_Icc a b) hx hy

end GiantVortex.ProfileStateCalculus
end
