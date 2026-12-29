module

public import GiantVortex.CHMOIVP
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Actual interface ODE smoothness and its weighted differentiated system.
No boundary, sign, parameter-range or extra regularity premise is required. -/

public section

open scoped ContDiff

namespace GiantVortex.InterfaceSmoothness

private def field (β : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 1, z 2 ^ 2 * z 0 + β * z 0 * (z 0 ^ 2 - 1), z 3, 2 * z 2 * z 0 ^ 2]

private theorem smooth_field (β : ℝ) : ContDiff ℝ ∞ (field β) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => z 1)
    fun_prop
  · change ContDiff ℝ ∞
      (fun z : Fin 4 → ℝ => z 2 ^ 2 * z 0 + β * z 0 * (z 0 ^ 2 - 1))
    fun_prop
  · change ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => z 3)
    fun_prop
  · change ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => 2 * z 2 * z 0 ^ 2)
    fun_prop

/-- Global classical solutions of the literal two interface equations are
smooth at every finite order, for every real β. -/
theorem contDiff_infty_profiles (β : ℝ) (Φ Γ : ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hode : ∀ x : ℝ,
      deriv (deriv Φ) x = Γ x ^ 2 * Φ x + β * Φ x * (Φ x ^ 2 - 1) ∧
      deriv (deriv Γ) x = 2 * Γ x * Φ x ^ 2) :
    ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Γ := by
  let W : ℝ → (Fin 4 → ℝ) := CHMOIVP.state Φ Γ
  have hW (x : ℝ) : HasDerivAt W (field β (W x)) x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt Φ (deriv Φ x) x
      exact (hΦ.differentiable (by decide) x).hasDerivAt
    · change HasDerivAt (deriv Φ) (Γ x ^ 2 * Φ x + β * Φ x * (Φ x ^ 2 - 1)) x
      rw [← (hode x).1]
      exact (hΦ.differentiable_deriv_two x).hasDerivAt
    · change HasDerivAt Γ (deriv Γ x) x
      exact (hΓ.differentiable (by decide) x).hasDerivAt
    · change HasDerivAt (deriv Γ) (2 * Γ x * Φ x ^ 2) x
      rw [← (hode x).2]
      exact (hΓ.differentiable_deriv_two x).hasDerivAt
  have hd : deriv W = fun x => field β (W x) := funext fun x => (hW x).deriv
  have hdiff : Differentiable ℝ W := fun x => (hW x).differentiableAt
  have hs : ContDiff ℝ ∞ W := by
    apply contDiff_infty.mpr
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from rfl]
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨hdiff, by simp, ?_⟩
      rw [hd]
      exact ((contDiff_infty.mp (smooth_field β)) n).comp ih
  exact ⟨contDiff_pi.mp hs 0, contDiff_pi.mp hs 2⟩

/-- Differentiating the actual classical interface equations produces the
weighted Jacobi identities for (Φ′,−Γ′), with C² regularity derived from the
equations themselves. Positivity of the coupling coefficient is a separate
consequence of the source profile signs. -/
theorem differentiated_equations (β : ℝ) (Φ Γ : ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hode : ∀ x : ℝ,
      deriv (deriv Φ) x = Γ x ^ 2 * Φ x + β * Φ x * (Φ x ^ 2 - 1) ∧
      deriv (deriv Γ) x = 2 * Γ x * Φ x ^ 2) :
    ContDiff ℝ 2 (deriv Φ) ∧ ContDiff ℝ 2 (fun x => -deriv Γ x) ∧
    (∀ x : ℝ,
      2 * deriv (deriv (deriv Φ)) x =
        (2 * (Γ x ^ 2 + β * (3 * Φ x ^ 2 - 1))) * deriv Φ x -
          (4 * Γ x * Φ x) * (-deriv Γ x) ∧
      deriv (deriv (fun t => -deriv Γ t)) x =
        (2 * Φ x ^ 2) * (-deriv Γ x) - (4 * Γ x * Φ x) * deriv Φ x) := by
  obtain ⟨hsΦ, hsΓ⟩ := contDiff_infty_profiles β Φ Γ hΦ hΓ hode
  have hsdΦ : ContDiff ℝ ∞ (deriv Φ) := (contDiff_infty_iff_deriv.mp hsΦ).2
  have hsdΓ : ContDiff ℝ ∞ (deriv Γ) := (contDiff_infty_iff_deriv.mp hsΓ).2
  refine ⟨hsdΦ.of_le (by simp), hsdΓ.neg.of_le (by simp), ?_⟩
  intro x
  have hΦx := (hΦ.differentiable (by decide) x).hasDerivAt
  have hΓx := (hΓ.differentiable (by decide) x).hasDerivAt
  have hdΦ : deriv (deriv Φ) =
      fun t => Γ t ^ 2 * Φ t + β * Φ t * (Φ t ^ 2 - 1) :=
    funext fun t => (hode t).1
  have hdΓ : deriv (deriv Γ) = fun t => 2 * Γ t * Φ t ^ 2 :=
    funext fun t => (hode t).2
  have hΦthird := (((hΓx.fun_pow 2).fun_mul hΦx).fun_add
    ((hΦx.const_mul β).fun_mul ((hΦx.fun_pow 2).sub_const 1))).deriv
  have hΓthird := (((hΓx.const_mul 2).fun_mul (hΦx.fun_pow 2))).deriv
  have hneg : deriv (deriv (fun t => -deriv Γ t)) x =
      -deriv (deriv (deriv Γ)) x := by
    have heq : deriv (fun t => -deriv Γ t) = fun t => -deriv (deriv Γ) t :=
      funext fun t => ((hΓ.differentiable_deriv_two t).hasDerivAt.neg).deriv
    rw [heq]
    exact (((contDiff_infty_iff_deriv.mp hsdΓ).2.differentiable (by simp) x).hasDerivAt.neg).deriv
  constructor
  · rw [hdΦ, hΦthird]
    ring
  · rw [hneg, hdΓ, hΓthird]
    ring

end GiantVortex.InterfaceSmoothness

end
