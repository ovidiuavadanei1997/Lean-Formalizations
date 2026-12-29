module

public import GiantVortex.LeftlineRatioLimitTransportV1
public import GiantVortex.LeftlineCoupledTailGlobalExtensionV1
public import GiantVortex.LeftlineTailLimitsGlobalTransportV1

/-! The actual normalized tail mode produces a unique globally admissible
classical Jacobi extension with literal physical normalization. Every tail
coordinate and both independent magnetic traces are preserved. -/

public section

open Real Set Filter
open scoped Topology

namespace GiantVortex.GlobalAdmissibleModeExtension

open WeberActualModelKernel

/-- True tail jets and the actual unit ratios produce the global admissible
Jacobi mode. There is no global solution, flow, C2 or asymptotic derivative
premise; the first profile is the literal physical source normalizer. -/
theorem existsUnique_global_admissible_extension_of_actual_mode
    (β : Ioo (0 : ℝ) 4) (Y : ℝ)
    (D ξ ξp ψ ψp V c dc r : C(Iic (-Y), ℝ))
    (hcoeff : ∀ y : Iic (-Y),
      V y = (interfaceOrbit β).2 y.val ^ 2 + (β : ℝ) *
        (3 * (interfaceOrbit β).1 y.val ^ 2 - 1) ∧
      c y = 2 * (interfaceOrbit β).2 y.val * (interfaceOrbit β).1 y.val ∧
      dc y = 4 * (interfaceOrbit β).2 y.val * (interfaceOrbit β).1 y.val ∧
      r y = 2 * (interfaceOrbit β).1 y.val ^ 2)
    (hjets : ∀ y : Iic (-Y),
      HasDerivWithinAt (clamp ξ) (ξp y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp ψ) (ψp y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp ξp) (V y * ξ y + c y * ψ y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp ψp) (dc y * ξ y + r y * ψ y) (Iic (-Y)) y.val)
    (hDpos : ∀ y, 0 < D y)
    (hDM : Tendsto (fun y : Iic (-Y) => D y /
      (rpow |y.val| ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * y.val ^ 2 / 2)))
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)))
    (hξD : Tendsto (fun y : Iic (-Y) => ξ y / D y)
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)))
    (hψ : Tendsto ψ (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)))
    (hψp : Tendsto ψp (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ))) :
    ∃! U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U ∧
      Tendsto (fun y : ℝ => U.1 y /
        (rpow |y| ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * y ^ 2 / 2)))
        atBot (𝓝 (1 : ℝ)) ∧
      Tendsto U.2 atBot (𝓝 (0 : ℝ)) ∧
      Tendsto (deriv U.2) atBot (𝓝 (0 : ℝ)) ∧
      ∀ y : Iic (-Y), U.1 y.val = ξ y ∧ U.2 y.val = ψ y ∧
        deriv U.1 y.val = ξp y ∧ deriv U.2 y.val = ψp y := by
  let M : ℝ → ℝ := fun y => rpow |y| ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * y ^ 2 / 2)
  have hξM : Tendsto (fun y : Iic (-Y) => ξ y / M y.val)
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)) :=
    LeftlineRatioLimitTransportV1.reference_limit_of_profile_ratio
      (fun y : Iic (-Y) => ξ y) (fun y : Iic (-Y) => D y) (fun y : Iic (-Y) => M y.val)
      (fun y => (hDpos y).ne') hξD hDM
  obtain ⟨U, hU, huniq⟩ :=
    LeftlineCoupledTailGlobalExtensionV1.existsUnique_global_extension_of_coupled_tail
      β (-Y) ξ ξp ψ ψp V c dc r hcoeff hjets
  have hlimits := LeftlineTailLimitsGlobalTransportV1.global_left_limits_of_actual_tail
    ξ ψ ψp M U (fun y => ⟨(hU.2 y).1, (hU.2 y).2.1, (hU.2 y).2.2.2⟩)
    hξM hψ hψp
  refine ⟨U, ⟨hU.1, hlimits.1, hlimits.2.1, hlimits.2.2, hU.2⟩, ?_⟩
  intro W hW
  exact huniq W ⟨hW.1, hW.2.2.2.2⟩

end GiantVortex.GlobalAdmissibleModeExtension

end
