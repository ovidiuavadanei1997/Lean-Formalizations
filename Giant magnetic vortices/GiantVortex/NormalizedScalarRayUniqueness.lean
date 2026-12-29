module

public import GiantVortex.ScalarRightRayClassification
public import GiantVortex.NormalizedModelLimits
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.NormNum

/-! Unrestricted uniqueness of C² ODE competitors with the same decaying normalization. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.NormalizedScalarRayUniqueness

theorem eqOn_of_same_normalization {Q u v D : ℝ → ℝ} {L : ℝ}
    (hu : ContDiffOn ℝ 2 u (Ici L)) (hv : ContDiffOn ℝ 2 v (Ici L))
    (huode : ∀ x ∈ Ici L, derivWithin (derivWithin u (Ici L)) (Ici L) x = Q x * u x)
    (hvode : ∀ x ∈ Ici L, derivWithin (derivWithin v (Ici L)) (Ici L) x = Q x * v x)
    (hvpos : ∀ x ∈ Ici L, 0 < v x)
    (hD : ∀ x ∈ Ici L, D x ≠ 0) (hDzero : Tendsto D atTop (𝓝 0))
    (hunorm : Tendsto (fun x => u x / D x) atTop (𝓝 1))
    (hvnorm : Tendsto (fun x => v x / D x) atTop (𝓝 1)) : EqOn u v (Ici L) := by
  have h := ScalarRightRayClassification.scale_eq_on_Ici_of_finite_ratio
    Q u (derivWithin u (Ici L)) v (derivWithin v (Ici L))
    (fun x hx => (hu.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
    (fun x hx => ((hu.derivWithin (uniqueDiffOn_Ici L) (by norm_num) :
      ContDiffOn ℝ 1 (derivWithin u (Ici L)) (Ici L)).differentiableOn_one x hx).hasDerivWithinAt.congr_deriv
        (huode x hx))
    (fun x hx => (hv.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
    (fun x hx => ((hv.derivWithin (uniqueDiffOn_Ici L) (by norm_num) :
      ContDiffOn ℝ 1 (derivWithin v (Ici L)) (Ici L)).differentiableOn_one x hx).hasDerivWithinAt.congr_deriv
        (hvode x hx))
    hvpos (NormalizedModelLimits.tendsto_zero_of_normalized_ratio hD hDzero hvnorm)
    (NormalizedModelLimits.ratio_tendsto_one_of_common_model hD hunorm hvnorm)
  exact fun x hx => by simpa only [one_mul] using (h x hx).1

end GiantVortex.NormalizedScalarRayUniqueness
end
