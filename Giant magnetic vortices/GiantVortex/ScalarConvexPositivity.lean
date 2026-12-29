module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-! The first-zero argument for a scalar equation with nonnegative potential. -/

public section
open Set
namespace GiantVortex.ScalarConvexPositivity

theorem positive_of_second_deriv_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv f) x)
    (hsecond : ∀ x ∈ Icc a b, 0 < f x → 0 ≤ deriv (deriv f) x)
    (ha : 0 < f a) (ha' : 0 ≤ deriv f a) : ∀ x ∈ Icc a b, 0 < f x := by
  have hc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (deriv f) (Icc a b) :=
    fun x hx => (hf' x hx).continuousAt.continuousWithinAt
  intro x hx
  by_contra hn
  have hnonempty : (Icc a b ∩ f ⁻¹' Iic 0).Nonempty := ⟨x, hx, le_of_not_gt hn⟩
  have hcompact : IsCompact (Icc a b ∩ f ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨z, hz, hmin⟩ := hcompact.exists_isLeast hnonempty
  have hbefore : ∀ t ∈ Ico a z, 0 < f t := by
    intro t ht
    by_contra hnt
    exact (not_le_of_gt ht.2) (hmin ⟨⟨ht.1, ht.2.le.trans hz.1.2⟩, le_of_not_gt hnt⟩)
  have hsub : Icc a z ⊆ Icc a b := Icc_subset_Icc_right hz.1.2
  have hdmono : MonotoneOn (deriv f) (Icc a z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a z) (hc'.mono hsub)
    · intro t ht
      exact (hf' t (hsub (interior_subset ht))).differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioo a z := by simpa only [interior_Icc] using ht
      exact hsecond t (hsub (interior_subset ht)) (hbefore t ⟨ht'.1.le, ht'.2⟩)
  have hdnonneg : ∀ t ∈ Icc a z, 0 ≤ deriv f t := fun t ht =>
    ha'.trans (hdmono ⟨le_rfl, hz.1.1⟩ ht ht.1)
  have hmono : MonotoneOn f (Icc a z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a z) (hc.mono hsub)
    · intro t ht
      exact (hf t (hsub (interior_subset ht))).differentiableWithinAt
    · intro t ht
      exact hdnonneg t (interior_subset ht)
  exact (ha.trans_le (hmono ⟨le_rfl, hz.1.1⟩ ⟨hz.1.1, le_rfl⟩ hz.1.1)).not_ge hz.2

theorem positive_and_deriv_positive {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv f) x)
    (hsecond : ∀ x ∈ Icc a b, 0 < f x → 0 ≤ deriv (deriv f) x)
    (ha : 0 < f a) (ha' : 0 < deriv f a) :
    ∀ x ∈ Icc a b, 0 < f x ∧ 0 < deriv f x := by
  have hp := positive_of_second_deriv_nonneg hf hf' hsecond ha ha'.le
  have hm : MonotoneOn (deriv f) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hf' x hx).continuousAt.continuousWithinAt)
    · intro x hx
      exact (hf' x (interior_subset hx)).differentiableWithinAt
    · intro x hx
      exact hsecond x (interior_subset hx) (hp x (interior_subset hx))
  intro x hx
  exact ⟨hp x hx, ha'.trans_le (hm ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1)⟩

end GiantVortex.ScalarConvexPositivity
end
