module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.IntervalH2V1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import GiantVortex.Frozen.BoundaryConvergenceV1
import GiantVortex.Frozen.RightQuantTailPropagationV1
import GiantVortex.Frozen.InterfaceRightTailAsymptoticsV1
import GiantVortex.ShapeLevels
import GiantVortex.ShapeRadius
import GiantVortex.ShapeLeft

/-! Theorem 1.2. The normalized transition and both tails at one coupling. -/

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem asymptotic_shape_v1 :
    ∀ β : Ioo (0 : ℝ) 4,
    (∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun y => U.1 (R + y)
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let f := (interfaceOrbit β).1
            let g := (interfaceOrbit β).2
            ∃ V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-M) M,
              V.val 0 =ᵐ[volume.restrict (Icc (-M) M)]
                (fun y => WithLp.toLp 2 ![Φ y - f y, Γ y - g y]) ∧
              V.val 1 =ᵐ[volume.restrict (Icc (-M) M)]
                (fun y => WithLp.toLp 2 ![deriv Φ y - deriv f y, deriv Γ y - deriv g y]) ∧
              ‖V.val‖ ≤ C / R) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → ∃! y : ℝ, (interfaceOrbit β).1 y = θ) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 →
        ∀ n : ℕ, 1 ≤ n →
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
          (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
            ∃! u : ℝ, 0 < u ∧ U.1 u = θ) ∧
    (∀ y₁ y₂ : ℝ, (interfaceOrbit β).1 y₁ < (interfaceOrbit β).1 y₂ → 0 < y₂ - y₁) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            (∀ θ ∈ Icc ε (1 - ε), ∀ y u : ℝ, (interfaceOrbit β).1 y = θ →
              0 < u → U.1 u = θ → |u - R - y| ≤ C / R) ∧
            (∀ θ₁ θ₂ : ℝ, ε ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ 1 - ε →
              ∀ y₁ y₂ u₁ u₂ : ℝ, (interfaceOrbit β).1 y₁ = θ₁ → (interfaceOrbit β).1 y₂ = θ₂ →
              0 < u₁ → U.1 u₁ = θ₁ → 0 < u₂ → U.1 u₂ = θ₂ →
              |(u₂ - u₁) - (y₂ - y₁)| ≤ C / R)) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            a * Real.sqrt (n : ℝ) ≤ R ∧ R ≤ b * Real.sqrt (n : ℝ)) ∧
    (∃ K₀ c : ℝ, 1 ≤ K₀ ∧ 0 < c ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let H := fun y => 1 - U.1 (R + y)
            let g := (interfaceOrbit β).2
            let h := fun y => 1 - (interfaceOrbit β).1 y
            ∀ y : ℝ, K ≤ y →
              |Γ y - g y| + |deriv Γ y - deriv g y| + |deriv (deriv Γ) y - deriv (deriv g) y| +
              (|H y - h y| + |deriv H y - deriv h y| + |deriv (deriv H) y - deriv (deriv h) y|)
                ≤ C / R * Real.exp (-c * y)) ∧
    (∃ Cβ : ℝ, 0 < Cβ ∧
      (∀ α : Ioo (0 : ℝ) (1 / 3), ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            L < R ^ (α : ℝ) ∧ R ^ (α : ℝ) < R ∧
            ∀ y : ℝ, L ≤ -y → -y ≤ R ^ (α : ℝ) →
              |U.1 (R + y) / (Cβ * |y| ^ ((Real.sqrt (β : ℝ) - 1) / 2) *
                Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)) - 1| ≤ ε) ∧
      (∃ C L : ℝ, 0 < C ∧ 1 ≤ L ∧ ∀ y : ℝ, L ≤ -y →
        |(interfaceOrbit β).1 y / (Cβ * |y| ^ ((Real.sqrt (β : ℝ) - 1) / 2) *
          Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)) - 1| ≤ C / |y| ^ 2)) ∧
    (∃ G H δ C Y : ℝ, 0 < G ∧ 0 < H ∧ 0 < δ ∧ 0 < C ∧ ∀ y : ℝ, Y ≤ y →
      |(interfaceOrbit β).2 y / (G * Real.exp (-Real.sqrt 2 * y)) - 1| +
      |(1 - (interfaceOrbit β).1 y) / (H * Real.exp (-Real.sqrt (2 * (β : ℝ)) * y)) - 1| ≤
        C * Real.exp (-δ * y)) :=
by
  intro β
  refine ⟨?_, ShapeLevels.interface_crossing β, ShapeLevels.radial_crossing β,
    ShapeLevels.ordered_separation β, ShapeLevels.positions_and_widths β, ?_, ?_,
    Shape.normal_side β, ?_⟩
  · intro M hM
    obtain ⟨C, hC, N, hN, hw⟩ :=
      boundary_convergence {β} isCompact_singleton ordConnected_singleton M hM
    refine ⟨C, hC, N, hN, ?_⟩
    intro n hn U hU hm
    obtain ⟨V, h₀, h₁, hb, _⟩ := hw β rfl n hn U hU hm
    exact ⟨V, h₀, h₁, hb⟩
  · obtain ⟨a, b, _, ha, hb, _, N, hN, hs⟩ := Shape.radius_and_slope β
    refine ⟨a, b, ha, hb, N, hN, ?_⟩
    intro n hn U hU hm
    exact ⟨(hs n hn U hU hm).1, (hs n hn U hU hm).2.1⟩
  · obtain ⟨K₀, c, hK₀, hc, hr⟩ :=
      right_quant_tail_propagation {β} isCompact_singleton ordConnected_singleton
    refine ⟨K₀, c, hK₀, hc, ?_⟩
    intro K hK
    obtain ⟨C, hC, N, hN, hjet⟩ := hr K hK
    exact ⟨C, hC, N, hN, hjet β rfl⟩
  · obtain ⟨G, H, hp, _, _, _, htail⟩ := interface_right_tail_asymptotics
    obtain ⟨δ, hδ, h⟩ := htail {β} isCompact_singleton.closure
    obtain ⟨C, Y, hC, he⟩ := h 0
    refine ⟨G β, H β, δ, C, Y, (hp β).1, (hp β).2, hδ, hC, ?_⟩
    intro y hy
    simpa only [iteratedDeriv_zero] using he β rfl 0 le_rfl y hy

end GiantVortex.Internal
end
