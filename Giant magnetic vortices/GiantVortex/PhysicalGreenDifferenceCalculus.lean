module

public import GiantVortex.IntervalJetCalculus
import Mathlib.Tactic.Ring

/-! Linear equations for the endpoint-corrected difference of intrinsic jets. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

/-- Subtract two forced equations and a homogeneous endpoint correction. -/
theorem corrected_difference_equation {K T : ℝ} (hKT : K ≤ T)
    (a b : Icc K T → ℝ) (F G : C(Icc K T, ℝ)) (φ ψ P : Jet K T)
    (hφ : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT (velocity φ))
      (a x*velocity φ x+b x*value φ x+F x) (Icc K T) (x:ℝ))
    (hψ : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT (velocity ψ))
      (a x*velocity ψ x+b x*value ψ x+G x) (Icc K T) (x:ℝ))
    (hP : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT (velocity P))
      (a x*velocity P x+b x*value P x) (Icc K T) (x:ℝ)) :
    ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT (velocity (φ-ψ-P)))
      (a x*velocity (φ-ψ-P) x+b x*value (φ-ψ-P) x+(F-G) x) (Icc K T) (x:ℝ) := by
  intro x
  apply (((hφ x).sub (hψ x)).sub (hP x)).congr_deriv
  change a x*velocity φ x+b x*value φ x+F x-
      (a x*velocity ψ x+b x*value ψ x+G x)-(a x*velocity P x+b x*value P x) =
    a x*(velocity φ x-velocity ψ x-velocity P x)+
      b x*(value φ x-value ψ x-value P x)+(F x-G x)
  ring

end GiantVortex.IntervalC1
end
