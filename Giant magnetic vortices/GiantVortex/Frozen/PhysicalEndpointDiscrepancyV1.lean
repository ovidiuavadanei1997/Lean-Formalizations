module

import GiantVortex.Internal.PhysicalEndpointDiscrepancyProviderV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- Lemma 10.7: the physical magnetic jet and normalized scalar Wronskian at
an arbitrary fixed logarithmic cutoff obey a common polynomial-loss bound
under the stated scalar-tail input. Increasing the logarithmic coefficient
makes both errors exponentially small. All constants and degree thresholds
are uniform on the compact parameter interval and over full radial minimizers.
The regular-origin mode is specified by its complete source characterization. -/
theorem physical_endpoint_discrepancy :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ σ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
        ∀ K : ℝ, K₀ ≤ K →
          (∀ Clog : ℝ, 0 < Clog →
            ∃ N : ℕ, ∃ hN : 2 ≤ N,
              ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
                ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                  let T := Clog * Real.sqrt (Real.log R)
                  let Φ : ℝ → ℝ := fun η => U.1 (R - η)
                  let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
                  let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
                  let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * Φ η
                  let H : ℝ → ℝ := fun η => Γ η - Γ₀ η
                  let δ := C * Real.exp (-c₀ * T ^ 2)
                  ∃ hKT : K < T, ∃ hTR : T < R,
                    2 * T < R - 1 ∧ δ ≤ 1 ∧
                    ∀ D E : C(Ico K R, ℝ),
                      D ⟨K, le_rfl, hKT.trans hTR⟩ = 1 →
                      (∃ F G : ℝ → ℝ,
                        (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                        (∀ x : Ico K R,
                          HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                          HasDerivWithinAt G
                            (((Γ₀ x) ^ 2 - (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x)
                            (Ico K R) (x : ℝ))) →
                      (∃ a : ℝ, 0 < a ∧ Tendsto
                        (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                        (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) →
                      (∀ η ∈ Ico T R,
                        |Φ η| + (1 + η)⁻¹ * |deriv Φ η| ≤ δ) →
                      |H T| + (1 + T)⁻¹ * |deriv H T| ≤ C * R ^ σ * δ ^ 2 ∧
                      |Ψ T * E ⟨T, hKT.le, hTR⟩ - deriv Ψ T * D ⟨T, hKT.le, hTR⟩| /
                        (|D ⟨T, hKT.le, hTR⟩| + (1 + T)⁻¹ * |E ⟨T, hKT.le, hTR⟩|) ≤ C * R ^ σ * δ ^ 2) ∧
          (∀ c₁ : ℝ, 0 < c₁ → c₁ < c₀ →
            ∃ Clog₀ : ℝ, 0 < Clog₀ ∧ ∀ Clog : ℝ, Clog₀ ≤ Clog →
              ∃ N : ℕ, ∃ hN : 2 ≤ N,
                ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
                  ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                  ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                    let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                    let T := Clog * Real.sqrt (Real.log R)
                    let Φ : ℝ → ℝ := fun η => U.1 (R - η)
                    let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
                    let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
                    let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * Φ η
                    let H : ℝ → ℝ := fun η => Γ η - Γ₀ η
                    let δ := C * Real.exp (-c₀ * T ^ 2)
                    ∃ hKT : K < T, ∃ hTR : T < R,
                      2 * T < R - 1 ∧ δ ≤ 1 ∧
                      ∀ D E : C(Ico K R, ℝ),
                        D ⟨K, le_rfl, hKT.trans hTR⟩ = 1 →
                        (∃ F G : ℝ → ℝ,
                          (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                          (∀ x : Ico K R,
                            HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                            HasDerivWithinAt G
                              (((Γ₀ x) ^ 2 - (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x)
                              (Ico K R) (x : ℝ))) →
                        (∃ a : ℝ, 0 < a ∧ Tendsto
                          (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                          (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) →
                        (∀ η ∈ Ico T R,
                          |Φ η| + (1 + η)⁻¹ * |deriv Φ η| ≤ δ) →
                        |H T| + (1 + T)⁻¹ * |deriv H T| ≤ C * Real.exp (-c₁ * T ^ 2) ∧
                        |Ψ T * E ⟨T, hKT.le, hTR⟩ - deriv Ψ T * D ⟨T, hKT.le, hTR⟩| /
                          (|D ⟨T, hKT.le, hTR⟩| + (1 + T)⁻¹ * |E ⟨T, hKT.le, hTR⟩|) ≤ C * Real.exp (-c₁ * T ^ 2)) :=

by
  exact GiantVortex.Internal.physical_endpoint_discrepancy_v1

end GiantVortex
end

