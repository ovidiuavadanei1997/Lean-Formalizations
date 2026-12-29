module

import GiantVortex.Internal.RightEndpointCompactProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.UniformSpace.UniformConvergence

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- Lemma 4.6: a global C² local limit of actual radial translates inherits
the weak signs and the superconducting right endpoint. -/
theorem right_endpoint_compact :
    ∀ β : Ioi (0 : ℝ), ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j),
      Tendsto n atTop atTop →
      ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : (∀ j, RadialAdmissible (n j) β (U j)),
      ∀ hmin : (∀ j V, RadialAdmissible (n j) β V → radialEnergy (n j) β (U j) ≤ radialEnergy (n j) β V),
      let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) β.property (hU j) (hmin j)
      let Φn : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
      let Γn : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
      ∀ Φ Γ : ℝ → ℝ, ContDiff ℝ 2 Φ → ContDiff ℝ 2 Γ →
      (∀ M : ℝ, 0 ≤ M → ∀ k : ℕ, k ≤ 2 →
        TendstoUniformlyOn (fun j => iteratedDeriv k (Φn j)) (iteratedDeriv k Φ) atTop (Icc (-M) M) ∧
        TendstoUniformlyOn (fun j => iteratedDeriv k (Γn j)) (iteratedDeriv k Γ) atTop (Icc (-M) M)) →
      (∀ y, deriv (deriv Φ) y = Γ y ^ 2 * Φ y + (β : ℝ) * Φ y * (Φ y ^ 2 - 1)) →
      (∀ y, deriv (deriv Γ) y = 2 * Γ y * Φ y ^ 2) →
      Tendsto Φ atBot (𝓝 0) →
      Tendsto (fun y => Γ y + Real.sqrt (β : ℝ) * y) atBot (𝓝 0) →
      (∀ y, 0 ≤ Φ y ∧ Φ y ≤ 1 ∧ 0 ≤ deriv Φ y ∧ 0 ≤ Γ y ∧ deriv Γ y ≤ 0) ∧
      Tendsto Φ atTop (𝓝 1) ∧ Tendsto Γ atTop (𝓝 0) :=

by
  exact GiantVortex.Internal.right_endpoint_compact_v1

end GiantVortex
end

