module

public import GiantVortex.WeberQuotientNumeric
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Genuine closed-domain derivatives of the relative growing-mode quotient. -/

public section
open Set
namespace GiantVortex.CoreWKB

/-- The ratio is C¹ wherever its denominator is nonzero. -/
theorem quotient_contDiffOn {s : Set ℝ} {d g : ℝ → ℝ} (A B : ℝ)
    (hd : ContDiffOn ℝ 1 d s) (hg : ContDiffOn ℝ 1 g s)
    (hd0 : ∀ x ∈ s, d x ≠ 0) :
    ContDiffOn ℝ 1 (fun x => (B / A) * (g x / d x)) s :=
  contDiffOn_const.mul (hg.div hd hd0)

/-- The derivative formula uses actual within derivatives, including at a
closed interval endpoint. -/
theorem quotient_hasDerivWithinAt {s : Set ℝ} {x A B dp gp : ℝ} {d g : ℝ → ℝ}
    (hd : HasDerivWithinAt d dp s x) (hg : HasDerivWithinAt g gp s x) (hd0 : d x ≠ 0) :
    HasDerivWithinAt (fun t => (B / A) * (g t / d t))
      ((B / A) * ((gp * d x - g x * dp) / d x ^ 2)) s x :=
  (hg.div hd hd0).const_mul (B / A)

/-- The relative growing value controls its normalized first jet whenever
both modes obey the finite-frame logarithmic-slope bounds. -/
theorem quotient_jet_bound {s : Set ℝ} {x A B dp gp p : ℝ} {d g : ℝ → ℝ}
    (hs : UniqueDiffWithinAt ℝ s x) (hp : 0 < p) (hd0 : 0 < d x) (hg0 : 0 ≤ g x)
    (hd : HasDerivWithinAt d dp s x) (hg : HasDerivWithinAt g gp s x)
    (hdp : |dp| ≤ 4 * p * d x) (hgp : |gp| ≤ 4 * p * g x) :
    let q : ℝ → ℝ := fun t => (B / A) * (g t / d t)
    |q x| + |derivWithin q s x| / p ≤ 9 * (|B| * g x / (|A| * d x)) := by
  have hderiv := quotient_hasDerivWithinAt (A := A) (B := B) hd hg hd0.ne'
  have hvalue : |(B / A) * (g x / d x)| = |B| * g x / (|A| * d x) := by
    rw [abs_mul, abs_div, abs_div, abs_of_nonneg hg0, abs_of_pos hd0]
    ring
  dsimp only
  rw [hderiv.derivWithin hs, hvalue]
  have h := quotient_derivative_bound (A := A) (B := B) hp hd0 hg0 hdp hgp
  linarith only [h]

end GiantVortex.CoreWKB
end
