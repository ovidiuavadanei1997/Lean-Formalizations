module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! The compact-maximum absorption step for a nonnegative continuous remainder. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem bound_of_compact_max_contraction {f : ℝ → ℝ} {a b B θ : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hθ : θ ≤ 1 / 2)
    (hineq : ∀ M : ℝ, 0 ≤ M → (∀ x ∈ Icc a b, f x ≤ M) →
      ∀ x ∈ Icc a b, f x ≤ B + θ * M) :
    ∀ x ∈ Icc a b, f x ≤ 2 * B := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf
  have hz0 : 0 ≤ f z := hf0 z hz
  have hself := hineq (f z) hz0 (fun x hx => hmax hx) z hz
  have hsmall := mul_le_mul_of_nonneg_right hθ hz0
  have hzB : f z ≤ 2 * B := by linarith only [hself, hsmall]
  exact fun x hx => (hmax hx).trans hzB

end GiantVortex.RadialCore
end
