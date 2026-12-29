module

public import GiantVortex.PhysicalEndpointUniformBounds
public import GiantVortex.PhysicalEndpointWindowGeometry
public import GiantVortex.RadialUniformRadiusEventually
import Mathlib.Tactic.Linarith

/-! Uniform logarithmic endpoint estimates with an arbitrary positive Gaussian input rate. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

theorem exists_physical_endpoint_logarithmic_bounds
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ K₀ : ℝ, 4 ≤ K₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ c₀ : ℝ, 0 < c₀ → ∀ K : ℝ, K₀ ≤ K →
        ∀ Clog : ℝ, 0 < Clog →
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
                  C ^ 2 ≤ R ∧ ∃ hKT : K < T, ∃ hTR : T < R,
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
                      |H T| + (1 + T)⁻¹ * |deriv H T| ≤ C * R ^ (9 : ℝ) * δ ^ 2 ∧
                      |Ψ T * E ⟨T, hKT.le, hTR⟩ - deriv Ψ T * D ⟨T, hKT.le, hTR⟩| /
                        (|D ⟨T, hKT.le, hTR⟩| + (1 + T)⁻¹ * |E ⟨T, hKT.le, hTR⟩|) ≤ C * R ^ (9 : ℝ) * δ ^ 2 := by
  obtain ⟨C, hC, K₀, hK₀, hbounds⟩ := RadialCore.exists_uniform_physical_endpoint_bounds J hJ
  refine ⟨K₀, hK₀, C, hC, fun c₀ hc₀ K hK Clog hClog => ?_⟩
  obtain ⟨Nb, hNb, hb⟩ := hbounds K hK
  obtain ⟨Nr, hNr, hr⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (physical_endpoint_window_eventually C c₀ K Clog hc₀ hClog)
  refine ⟨max Nb Nr, hNb.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R T Φ Γ Γ₀ Ψ H δ
  have hwindow := hr β hβ n ((le_max_right _ _).trans hn) U hU hmin
  have hTR : T < R := by linarith only [hK₀, hK, hwindow.2.1, hwindow.2.2.1]
  refine ⟨hwindow.2.2.2.2, hwindow.2.1, hTR, hwindow.2.2.1, hwindow.2.2.2.1, ?_⟩
  simpa only [Real.rpow_ofNat] using hb β hβ n ((le_max_left _ _).trans hn) U hU hmin T δ
    hwindow.2.1 hTR hwindow.2.2.1 (mul_nonneg hC.le (Real.exp_pos _).le) hwindow.2.2.2.1

end GiantVortex
end
