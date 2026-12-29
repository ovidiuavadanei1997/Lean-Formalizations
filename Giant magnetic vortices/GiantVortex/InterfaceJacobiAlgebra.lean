module

public import GiantVortex.InterfaceSmoothness
public import GiantVortex.CooperativeLiouville
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A conditional Jacobi algebra helper for the literal interface equations.

The literal interface and Jacobi equations are the hypotheses. The strict
ground-pair and coupling signs are explicit hypotheses; its C² regularity
and weighted equations are derived from the interface equations. No endpoint,
parameter-range, or ground-pair bound is assumed. This ordinary
helper does not select or refer to a canonical physical interface. -/

public section

open scoped ContDiff

namespace GiantVortex.InterfaceJacobiAlgebra

private theorem second_deriv_neg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (deriv (fun t => -f t)) x = -deriv (deriv f) x := by
  have heq : deriv (fun t => -f t) = fun t => -deriv f t :=
    funext fun t => ((hf.differentiable (by norm_num) t).hasDerivAt.neg).deriv
  rw [heq]
  exact ((hf.differentiable_deriv_two x).hasDerivAt.neg).deriv

/-- Any bounded classical Jacobi field along a classical interface pair with
strictly positive translation ground pair and coupling is a common constant
multiple of the actual translation field. This statement applies to every
real β and requires no endpoint or bound on the ground pair. -/
theorem bounded_jacobi_eq_translation
    (β : ℝ) (Φ Γ ξ ψ : ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 Φ) (hΓ : ContDiff ℝ 2 Γ)
    (hode : ∀ x : ℝ,
      deriv (deriv Φ) x = Γ x ^ 2 * Φ x + β * Φ x * (Φ x ^ 2 - 1) ∧
      deriv (deriv Γ) x = 2 * Γ x * Φ x ^ 2)
    (hΦpos : ∀ x : ℝ, 0 < deriv Φ x)
    (hΓneg : ∀ x : ℝ, deriv Γ x < 0)
    (hcoupling : ∀ x : ℝ, 0 < Γ x * Φ x)
    (hξ : ContDiff ℝ 2 ξ) (hψ : ContDiff ℝ 2 ψ)
    (hjacobi : ∀ x : ℝ,
      deriv (deriv ξ) x =
        (Γ x ^ 2 + β * (3 * Φ x ^ 2 - 1)) * ξ x + 2 * Γ x * Φ x * ψ x ∧
      deriv (deriv ψ) x = 4 * Γ x * Φ x * ξ x + 2 * Φ x ^ 2 * ψ x)
    (hbounded : ∃ M : ℝ, ∀ x : ℝ, |ξ x| ≤ M ∧ |ψ x| ≤ M) :
    ∃ a : ℝ, ∀ x : ℝ,
      ξ x = a * deriv Φ x ∧ ψ x = a * deriv Γ x := by
  obtain ⟨hp, hq, hground⟩ :=
    InterfaceSmoothness.differentiated_equations β Φ Γ hΦ hΓ hode
  have hqpos : ∀ x : ℝ, 0 < -deriv Γ x := fun x => neg_pos.mpr (hΓneg x)
  have hcpos : ∀ x : ℝ, 0 < 4 * Γ x * Φ x := by
    intro x
    simpa only [mul_assoc] using
      (mul_pos (by norm_num : (0 : ℝ) < 4) (hcoupling x))
  have hweighted : ∀ x : ℝ,
      2 * deriv (deriv ξ) x =
        (2 * (Γ x ^ 2 + β * (3 * Φ x ^ 2 - 1))) * ξ x -
          (4 * Γ x * Φ x) * (-ψ x) ∧
      deriv (deriv (fun t => -ψ t)) x =
        (2 * Φ x ^ 2) * (-ψ x) - (4 * Γ x * Φ x) * ξ x := by
    intro x
    constructor
    · rw [(hjacobi x).1]
      ring
    · rw [second_deriv_neg hψ, (hjacobi x).2]
      ring
  have hboundedNeg : ∃ M : ℝ, ∀ x : ℝ, |ξ x| ≤ M ∧ |(-ψ x)| ≤ M := by
    obtain ⟨M, hM⟩ := hbounded
    refine ⟨M, fun x => ⟨(hM x).1, ?_⟩⟩
    simpa only [abs_neg] using (hM x).2
  obtain ⟨a, ha⟩ := CooperativeLiouville.bounded_jacobi_proportional
    (deriv Φ) (fun x => -deriv Γ x) ξ (fun x => -ψ x)
    (fun x => 2 * (Γ x ^ 2 + β * (3 * Φ x ^ 2 - 1)))
    (fun x => 2 * Φ x ^ 2) (fun x => 4 * Γ x * Φ x)
    hp hq hξ hψ.neg hΦpos hqpos hcpos hground hweighted hboundedNeg
  refine ⟨a, fun x => ⟨(ha x).1, ?_⟩⟩
  have hneg : -ψ x = -(a * deriv Γ x) := by
    simpa only [mul_neg] using (ha x).2
  exact neg_injective hneg

end GiantVortex.InterfaceJacobiAlgebra

end
