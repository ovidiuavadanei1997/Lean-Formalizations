module

public import GiantVortex.WeberQuotientCalculus
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform value and genuine first-jet estimates on the smaller overlap. -/

public section
open Set
namespace GiantVortex.CoreWKB

/-- The signed quotient has exactly the unsigned relative size appearing in
the recessive-selection statement. -/
theorem abs_mode_quotient {A B d g : ℝ} (hd : 0 ≤ d) (hg : 0 ≤ g) :
    |(B / A) * (g / d)| = |B| * g / (|A| * d) := by
  rw [abs_mul, abs_div, abs_div, abs_of_nonneg hg, abs_of_nonneg hd]
  ring

/-- Actual mode derivatives on the larger closed interval give the full C¹
relative error bound on the smaller one, including its endpoints. -/
theorem quotient_window_bound {L M T A B : ℝ} {d g p : ℝ → ℝ}
    (hLM : L < M) (hMT : M ≤ T)
    (hd : ContDiffOn ℝ 2 d (Icc L T)) (hg : ContDiffOn ℝ 2 g (Icc L T))
    (hpos : ∀ x ∈ Icc L T, 0 < p x ∧ 0 < d x ∧ 0 ≤ g x)
    (hslopes : ∀ x ∈ Icc L T,
      |derivWithin d (Icc L T) x| ≤ 4 * p x * d x ∧
      |derivWithin g (Icc L T) x| ≤ 4 * p x * g x) :
    let q : ℝ → ℝ := fun x => (B / A) * (g x / d x)
    ContDiffOn ℝ 1 q (Icc L M) ∧ ∀ x ∈ Icc L M,
      |q x| + |derivWithin q (Icc L M) x| / p x ≤
        9 * sSup ((fun y => |B| * g y / (|A| * d y)) '' Icc L M) := by
  let q : ℝ → ℝ := fun x => (B / A) * (g x / d x)
  have hsub : Icc L M ⊆ Icc L T := fun x hx => ⟨hx.1, hx.2.trans hMT⟩
  have hq : ContDiffOn ℝ 1 q (Icc L M) := quotient_contDiffOn A B
    ((hd.of_le (by norm_num)).mono hsub) ((hg.of_le (by norm_num)).mono hsub)
    (fun x hx => (hpos x (hsub hx)).2.1.ne')
  have habs : ∀ x ∈ Icc L M, |q x| = |B| * g x / (|A| * d x) :=
    fun x hx => abs_mode_quotient (hpos x (hsub hx)).2.1.le (hpos x (hsub hx)).2.2
  have hcont : ContinuousOn (fun x => |B| * g x / (|A| * d x)) (Icc L M) :=
    hq.continuousOn.abs.congr (fun x hx => (habs x hx).symm)
  have hbdd := isCompact_Icc.bddAbove_image hcont
  refine ⟨hq, ?_⟩
  intro x hx
  have hdj := (((hd.differentiableOn (by norm_num)) x (hsub hx)).hasDerivWithinAt).mono hsub
  have hgj := (((hg.differentiableOn (by norm_num)) x (hsub hx)).hasDerivWithinAt).mono hsub
  have hjet := quotient_jet_bound (A := A) (B := B) ((uniqueDiffOn_Icc hLM) x hx)
    (hpos x (hsub hx)).1 (hpos x (hsub hx)).2.1 (hpos x (hsub hx)).2.2
    hdj hgj (hslopes x (hsub hx)).1 (hslopes x (hsub hx)).2
  exact hjet.trans (mul_le_mul_of_nonneg_left (le_csSup hbdd (mem_image_of_mem _ hx)) (by norm_num))

end GiantVortex.CoreWKB
end
