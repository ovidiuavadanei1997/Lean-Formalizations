module

public import GiantVortex.HalfLineWeightedJetBasic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Equality of half-line values determines their within derivatives, including
the finite endpoint. -/

public section
open Set
namespace GiantVortex.HalfLineC1

theorem velocity_eq_of_value_eq {a : ℝ} {w₀ w₁ : C(Ici a, ℝ)}
    (z : Jet a w₀ w₁) (f fp : ℝ → ℝ)
    (hvalue : ∀ x : Ici a, value z x = f x)
    (hderiv : ∀ x : Ici a, HasDerivWithinAt f (fp x) (Ici a) (x : ℝ)) :
    ∀ x : Ici a, velocity z x = fp x := by
  obtain ⟨g, hg, hgd⟩ := exists_representative z
  intro x
  exact (((hgd x).congr_of_mem
    (fun y hy => ((hg ⟨y, hy⟩).trans (hvalue ⟨y, hy⟩)).symm) x.property).derivWithin
      (uniqueDiffOn_Ici a x x.property)).symm.trans
        ((hderiv x).derivWithin (uniqueDiffOn_Ici a x x.property))

end GiantVortex.HalfLineC1
end
