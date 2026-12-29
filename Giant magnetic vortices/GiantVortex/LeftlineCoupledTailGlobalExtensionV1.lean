module

public import GiantVortex.InterfaceJacobiLeftRayExtension
public import GiantVortex.WeberActualModelKernel
import Mathlib.Tactic.FinCases

/-! The actual four within-jets give the global classical Jacobi extension.
Every tail coordinate, including both velocities at the endpoint, is retained. -/

public section

open Set
open scoped Topology

namespace GiantVortex.LeftlineCoupledTailGlobalExtensionV1

open WeberActualModelKernel

/-- Actual coupled jets with the literal physical coefficients have a unique
global C2 Jacobi extension agreeing with all four coordinates on the closed ray. -/
theorem existsUnique_global_extension_of_coupled_tail
    (β : Ioo (0 : ℝ) 4) (b : ℝ)
    (ξ ξp ψ ψp V c dc r : C(Iic b, ℝ))
    (hcoeff : ∀ y : Iic b,
      V y = (interfaceOrbit β).2 y.val ^ 2 + (β : ℝ) *
        (3 * (interfaceOrbit β).1 y.val ^ 2 - 1) ∧
      c y = 2 * (interfaceOrbit β).2 y.val * (interfaceOrbit β).1 y.val ∧
      dc y = 4 * (interfaceOrbit β).2 y.val * (interfaceOrbit β).1 y.val ∧
      r y = 2 * (interfaceOrbit β).1 y.val ^ 2)
    (hjets : ∀ y : Iic b,
      HasDerivWithinAt (clamp ξ) (ξp y) (Iic b) y.val ∧
      HasDerivWithinAt (clamp ψ) (ψp y) (Iic b) y.val ∧
      HasDerivWithinAt (clamp ξp) (V y * ξ y + c y * ψ y) (Iic b) y.val ∧
      HasDerivWithinAt (clamp ψp) (dc y * ξ y + r y * ψ y) (Iic b) y.val) :
    ∃! U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U ∧
      ∀ y : Iic b,
        U.1 y.val = ξ y ∧ U.2 y.val = ψ y ∧
        deriv U.1 y.val = ξp y ∧ deriv U.2 y.val = ψp y := by
  let f : ℝ → (Fin 4 → ℝ) := fun t =>
    ![clamp ξ t, clamp ψ t, clamp ξp t, clamp ψp t]
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact clamp_continuous ξ
    · exact clamp_continuous ψ
    · exact clamp_continuous ξp
    · exact clamp_continuous ψp
  have hdf : ∀ t : ℝ, t < b → HasDerivAt f
      (InterfaceJacobiMatrix.field β t (f t)) t := by
    intro t ht
    let y : Iic b := ⟨t, ht.le⟩
    have hn : Iic b ∈ 𝓝 t := Iic_mem_nhds ht
    rw [InterfaceJacobiMatrix.field_apply]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [f, y, clamp_apply ξp ht.le] using ((hjets y).1.hasDerivAt hn)
    · simpa [f, y, clamp_apply ψp ht.le] using ((hjets y).2.1.hasDerivAt hn)
    · simpa [f, y, clamp_apply ξ ht.le, clamp_apply ψ ht.le,
        (hcoeff y).1, (hcoeff y).2.1] using ((hjets y).2.2.1.hasDerivAt hn)
    · simpa [f, y, clamp_apply ξ ht.le, clamp_apply ψ ht.le,
        (hcoeff y).2.2.1, (hcoeff y).2.2.2] using ((hjets y).2.2.2.hasDerivAt hn)
  obtain ⟨U, hU, huniq⟩ :=
    InterfaceJacobiIVP.existsUnique_jacobi_extension_of_left_ray β b f hf.continuousOn hdf
  refine ⟨U, ⟨hU.1, ?_⟩, ?_⟩
  · intro y
    have hs := hU.2 y.val y.property
    have hi (i : Fin 4) := congrArg (fun z : Fin 4 → ℝ => z i) hs
    exact ⟨by simpa [f, clamp_apply ξ y.property] using hi 0,
      by simpa [f, clamp_apply ψ y.property] using hi 1,
      by simpa [f, clamp_apply ξp y.property] using hi 2,
      by simpa [f, clamp_apply ψp y.property] using hi 3⟩
  · intro W hW
    apply huniq W
    refine ⟨hW.1, ?_⟩
    intro t ht
    have hw := hW.2 ⟨t, ht⟩
    ext i
    fin_cases i
    · simpa [f, clamp_apply ξ ht] using hw.1
    · simpa [f, clamp_apply ψ ht] using hw.2.1
    · simpa [f, clamp_apply ξp ht] using hw.2.2.1
    · simpa [f, clamp_apply ψp ht] using hw.2.2.2

end GiantVortex.LeftlineCoupledTailGlobalExtensionV1

end
