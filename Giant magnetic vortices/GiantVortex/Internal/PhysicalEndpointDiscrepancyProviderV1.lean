module

public import GiantVortex.PhysicalEndpointLogarithmicBounds
public import GiantVortex.PolynomialGaussianLogAbsorption
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.Linarith

/-! The complete physical endpoint discrepancy statement, assembled below its public anchor. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem physical_endpoint_discrepancy_v1 :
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
  intro J hJ _hJo
  obtain ⟨K₀, hK₀, C, hC, hlog⟩ := exists_physical_endpoint_logarithmic_bounds J hJ
  refine ⟨K₀, lt_of_lt_of_le (by norm_num) hK₀, 9, 1, C, zero_lt_one, hC, fun K hK => ⟨?_, ?_⟩⟩
  · intro Clog hClog
    obtain ⟨N, hN, h⟩ := hlog 1 zero_lt_one K hK Clog hClog
    exact ⟨N, hN, fun β hβ n hn U hU hmin => (h β hβ n hn U hU hmin).2⟩
  · intro c₁ _hc₁ hc₁₀
    have hgap : 0 < (2 * 1 - c₁) / ((9 : ℝ) + 1) :=
      div_pos (by linarith only [hc₁₀]) (by norm_num)
    refine ⟨1 + 1 / ((2 * 1 - c₁) / (9 + 1)),
      add_pos zero_lt_one (div_pos zero_lt_one hgap), fun Clog hClog => ?_⟩
    obtain ⟨N, hN, h⟩ := hlog 1 zero_lt_one K hK Clog
      ((add_pos zero_lt_one (div_pos zero_lt_one hgap)).trans_le hClog)
    refine ⟨N, hN, ?_⟩
    intro β hβ n hn U hU hmin R T Φ Γ Γ₀ Ψ H δ
    obtain ⟨hC₂, hKT, hTR, hgeometry, hδ, hpoly⟩ := h β hβ n hn U hU hmin
    have hR : 1 ≤ R := by linarith only [hK₀, hK, hKT, hTR]
    have habsorb := logarithmic_polynomial_gaussian_absorption hR (by norm_num : (0 : ℝ) ≤ 9)
      zero_lt_one hc₁₀ hC.le hC₂ hClog
    exact ⟨hKT, hTR, hgeometry, hδ, fun D E hDK hODE hlim htail =>
      ⟨(hpoly D E hDK hODE hlim htail).1.trans habsorb,
        (hpoly D E hDK hODE hlim htail).2.trans habsorb⟩⟩

end GiantVortex.Internal
end
