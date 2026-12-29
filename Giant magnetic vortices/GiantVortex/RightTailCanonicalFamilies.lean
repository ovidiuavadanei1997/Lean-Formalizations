module

public import GiantVortex.RightTailCompactFamilies
public import GiantVortex.RightTailTraceRegularity
public import GiantVortex.Frozen.InterfaceRightTailAsymptoticsV1

/-! The common contraction and two-amplitude regularity part of Lemma 8.5.
The centers are the positive coefficients of the canonical interface. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightTail

theorem exists_canonical_families :
    ∃ G H : Ioo (0 : ℝ) 4 → ℝ,
      (∀ β, 0 < G β ∧ 0 < H β) ∧ Continuous G ∧ Continuous H ∧
      (∀ β, Tendsto (fun y : ℝ => (interfaceOrbit β).2 y /
          (G β * Real.exp (-Real.sqrt 2 * y))) atTop (𝓝 (1 : ℝ)) ∧
        Tendsto (fun y : ℝ => (1 - (interfaceOrbit β).1 y) /
          (H β * Real.exp (-Real.sqrt (2 * (β : ℝ)) * y))) atTop (𝓝 (1 : ℝ))) ∧
      ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → ∀ D : ℝ,
      ∃ b : ℝ, 0 < b ∧ D < b ∧ ∃ A : ℝ, 0 < A ∧ ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ K : Ioi (0 : ℝ), K₀ ≤ (K : ℝ) →
        let κ := A * Real.exp (-(3 * margin J) * (K : ℝ))
        κ ≤ 1/3 ∧ ∀ β ∈ J,
          family β K none (G β,H β) b κ ∧
          (∀ R : ℝ, R₀ ≤ R → family β K (some R) (G β,H β) b κ) ∧
          ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            family β K (some (radialMagneticRadius (hN.trans hn) β.property.1 hU hmin))
              (G β,H β) b κ := by
  obtain ⟨G, H, hp, hG, hH, ht, _⟩ := interface_right_tail_asymptotics
  exact ⟨G, H, hp, hG, hH, fun β => by
    simpa only [iteratedDeriv_zero, pow_zero, one_mul] using ht β 0,
    fun J hJ D => compact_families G H hG hH J hJ D⟩

end GiantVortex.RightTail
end
