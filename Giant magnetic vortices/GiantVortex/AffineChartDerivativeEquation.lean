module

public import GiantVortex.ContractiveChartDerivative

/-! The differentiated affine-amplitude equation for a supplied within derivative. -/

public section
open Set
namespace GiantVortex.NonlinearLeft

theorem affine_chart_derivative_equation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set ℝ} {C : ℝ} (hC : C ∈ s)
    (hs : UniqueDiffWithinAt ℝ s C) (v : E) (Q : E → E) (Z : ℝ → E)
    (D : E) (hD : HasDerivWithinAt Z D s C)
    (A : E →L[ℝ] E) (hQ : HasFDerivAt Q A (Z C))
    (hfix : ∀ t ∈ s, t • v+Q (Z t) = Z t) : D = v+A D := by
  have hsum : HasDerivWithinAt (fun t => t • v+Q (Z t)) (v+A D) s C := by
    simpa only [one_smul,Function.comp_def,id_eq] using
      ((hasDerivWithinAt_id C s).smul_const v).fun_add (hQ.comp_hasDerivWithinAt C hD)
  exact (hD.derivWithin hs).symm.trans
    ((hsum.congr_of_mem (fun t ht => (hfix t ht).symm) hC).derivWithin hs)

end GiantVortex.NonlinearLeft
end
