module

public import GiantVortex.HalfLineWeightedJetAlgebra

/-! Identify the intrinsic first derivative from any representative of the values. -/

public section
open Set
namespace GiantVortex.HalfLineC1

theorem velocity_eq_of_value {K : ℝ} {w dw : C(Ici K, ℝ)}
    (z : Jet K w dw) {f fp : ℝ → ℝ}
    (hf : ∀ x : Ici K, value z x = f x)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt f (fp x) (Ici K) x) :
    ∀ x : Ici K, velocity z x = fp x := by
  intro x
  have h := (hasDerivWithinAt_extend_of_mem z.property x).congr_of_mem
    (fun t ht => (hf ⟨t,ht⟩).symm.trans (extend_coe (value z) ⟨t,ht⟩).symm) x.property
  exact (h.derivWithin (uniqueDiffOn_Ici K x x.property)).symm.trans
    ((hd x x.property).derivWithin (uniqueDiffOn_Ici K x x.property))

end GiantVortex.HalfLineC1
end
