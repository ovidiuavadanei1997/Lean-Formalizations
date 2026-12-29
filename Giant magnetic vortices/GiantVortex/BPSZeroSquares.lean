module

public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Analysis.SpecialFunctions.Exp
import GiantVortex.BPSOrbit
import GiantVortex.BPSFactorization
import GiantVortex.BPSBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A homogeneous normalized Jacobi field solves the first-order linearized
BPS equations. No integrability of the field or of its derivative is assumed. -/
public section
open Filter
open scoped Topology
namespace GiantVortex.BPS

theorem linearized_equations
    (β : Set.Ioo (0 : ℝ) 4) (hβ : (β : ℝ) = 1)
    (V : (ℝ → ℝ) × (ℝ → ℝ))
    (hV : InterfaceJacobiSolution β V)
    (hleft : ∃ A : ℝ,
      Tendsto (fun y : ℝ => V.1 y / Real.exp (-(y ^ 2) / 2))
        atBot (𝓝 A))
    (hnormalized :
      Tendsto V.2 atBot (𝓝 0) ∧
      Tendsto (deriv V.2) atBot (𝓝 0))
    (hright :
      Tendsto V.1 atTop (𝓝 0) ∧
      Tendsto V.2 atTop (𝓝 0)) :
    ∀ t, deriv V.1 t = (interfaceOrbit β).2 t * V.1 t + (interfaceOrbit β).1 t * V.2 t ∧
      deriv V.2 t = 2 * (interfaceOrbit β).1 t * V.1 t := by
  let f := (interfaceOrbit β).1
  let g := (interfaceOrbit β).2
  have hc : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hd := finite_factorization f g V.1 V.2 (hc.1.differentiable (by norm_num))
    (hc.2.1.differentiable (by norm_num)) (first_order β hβ) hV.1 hV.2.1
    (fun t => by simpa only [hβ, one_mul] using hV.2.2.1 t) hV.2.2.2
  obtain ⟨hl, hr⟩ := boundary_limits β hβ V hV hleft hnormalized hright
  obtain ⟨_, _, hzero⟩ := whole_line_factorization hd.1 (fun t => by positivity) hd.2 hl hr
  intro t
  have hv := hzero t
  have ha := sq_nonneg (deriv V.1 t - g t * V.1 t - f t * V.2 t)
  have hb := sq_nonneg (deriv V.2 t - 2 * f t * V.1 t)
  have he := sq_eq_zero_iff.mp (le_antisymm (by linarith only [hv, hb]) ha)
  have he' := sq_eq_zero_iff.mp (le_antisymm (by linarith only [hv, ha]) hb)
  change deriv V.1 t = g t * V.1 t + f t * V.2 t ∧ deriv V.2 t = 2 * f t * V.1 t
  exact ⟨by linarith only [he], sub_eq_zero.mp he'⟩

end GiantVortex.BPS
end
