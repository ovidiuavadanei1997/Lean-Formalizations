module

public import GiantVortex.InterfaceJacobiMatrix
public import GiantVortex.WeberActualModelKernel
import Mathlib.Tactic.FinCases

/-! Every unrestricted global classical Jacobi solution supplies the literal
four actual continuous closed-ray maps and compatible within derivatives. -/

public section

open Set

namespace GiantVortex.LeftlineRawJacobiRayRestrictionV1

open WeberActualModelKernel

/-- Restrict an actual unrestricted global solution; all four genuine jets
are produced, rather than a derivative trace or weighted class assumed. -/
theorem exists_actual_closed_ray_restriction
    {β : Ioo (0 : ℝ) 4} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : InterfaceJacobiSolution β U) (b : ℝ)
    (V c dc r : C(Iic b, ℝ))
    (hcoeff : ∀ y : Iic b,
      V y = (interfaceOrbit β).2 y.val ^ 2 + (β : ℝ) *
        (3 * (interfaceOrbit β).1 y.val ^ 2 - 1) ∧
      c y = 2 * (interfaceOrbit β).2 y.val * (interfaceOrbit β).1 y.val ∧
      dc y = 4 * (interfaceOrbit β).2 y.val * (interfaceOrbit β).1 y.val ∧
      r y = 2 * (interfaceOrbit β).1 y.val ^ 2) :
    ∃ ξ ξp ψ ψp : C(Iic b, ℝ), ∀ y : Iic b,
      (ξ y = U.1 y.val ∧ ψ y = U.2 y.val ∧
        ξp y = deriv U.1 y.val ∧ ψp y = deriv U.2 y.val) ∧
      HasDerivWithinAt (clamp ξ) (ξp y) (Iic b) y.val ∧
      HasDerivWithinAt (clamp ψ) (ψp y) (Iic b) y.val ∧
      HasDerivWithinAt (clamp ξp) (V y * ξ y + c y * ψ y) (Iic b) y.val ∧
      HasDerivWithinAt (clamp ψp) (dc y * ξ y + r y * ψ y) (Iic b) y.val := by
  let ξ : C(Iic b, ℝ) := ⟨fun y => U.1 y.val, hU.1.continuous.comp continuous_subtype_val⟩
  let ψ : C(Iic b, ℝ) := ⟨fun y => U.2 y.val, hU.2.1.continuous.comp continuous_subtype_val⟩
  let ξp : C(Iic b, ℝ) := ⟨fun y => deriv U.1 y.val,
    hU.1.continuous_deriv (by decide) |>.comp continuous_subtype_val⟩
  let ψp : C(Iic b, ℝ) := ⟨fun y => deriv U.2 y.val,
    hU.2.1.continuous_deriv (by decide) |>.comp continuous_subtype_val⟩
  have hξeq : ∀ t ∈ Iic b, clamp ξ t = U.1 t := by
    intro t ht
    rw [clamp_apply ξ ht]
    rfl
  have hψeq : ∀ t ∈ Iic b, clamp ψ t = U.2 t := by
    intro t ht
    rw [clamp_apply ψ ht]
    rfl
  have hξpeq : ∀ t ∈ Iic b, clamp ξp t = deriv U.1 t := by
    intro t ht
    rw [clamp_apply ξp ht]
    rfl
  have hψpeq : ∀ t ∈ Iic b, clamp ψp t = deriv U.2 t := by
    intro t ht
    rw [clamp_apply ψp ht]
    rfl
  refine ⟨ξ, ξp, ψ, ψp, ?_⟩
  intro y
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact ((hU.1.differentiable (by decide) y.val).hasDerivAt.hasDerivWithinAt).congr_of_mem
      hξeq y.property
  · exact ((hU.2.1.differentiable (by decide) y.val).hasDerivAt.hasDerivWithinAt).congr_of_mem
      hψeq y.property
  · have h := (hU.1.differentiable_deriv_two y.val).hasDerivAt
    rw [hU.2.2.1 y.val] at h
    rw [(hcoeff y).1, (hcoeff y).2.1]
    exact h.hasDerivWithinAt.congr_of_mem hξpeq y.property
  · have h := (hU.2.1.differentiable_deriv_two y.val).hasDerivAt
    rw [hU.2.2.2 y.val] at h
    rw [(hcoeff y).2.2.1, (hcoeff y).2.2.2]
    exact h.hasDerivWithinAt.congr_of_mem hψpeq y.property

end GiantVortex.LeftlineRawJacobiRayRestrictionV1

end
