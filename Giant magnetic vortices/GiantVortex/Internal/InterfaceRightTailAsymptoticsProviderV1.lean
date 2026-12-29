module

public import GiantVortex.RightTailCanonicalCoefficients
public import GiantVortex.RightTailRelativeClosure

public section

open Set Filter
open scoped Topology

namespace GiantVortex.Internal

theorem interface_right_tail_asymptotics_v1 :
    ∃ G H : (Set.Ioo (0 : ℝ) 4) → ℝ,
      (∀ β : Set.Ioo (0 : ℝ) 4, 0 < G β ∧ 0 < H β) ∧
      Continuous G ∧ Continuous H ∧
      (∀ β : Set.Ioo (0 : ℝ) 4, ∀ k : ℕ,
        Tendsto
          (fun y : ℝ =>
            iteratedDeriv k (interfaceOrbit β).2 y /
              ((-Real.sqrt (2 : ℝ)) ^ k * G β *
                Real.exp (-Real.sqrt (2 : ℝ) * y)))
          atTop (𝓝 (1 : ℝ)) ∧
        Tendsto
          (fun y : ℝ =>
            iteratedDeriv k (fun t : ℝ => 1 - (interfaceOrbit β).1 t) y /
              ((-Real.sqrt (2 * (β : ℝ))) ^ k * H β *
                Real.exp (-Real.sqrt (2 * (β : ℝ)) * y)))
          atTop (𝓝 (1 : ℝ))) ∧
      (∀ J : Set (Set.Ioo (0 : ℝ) 4), IsCompact (closure J) →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ k : ℕ, ∃ C Y : ℝ, 0 < C ∧
            ∀ β ∈ J, ∀ j : ℕ, j ≤ k → ∀ y : ℝ, Y ≤ y →
              |iteratedDeriv j
                  (fun t : ℝ =>
                    (interfaceOrbit β).2 t /
                      (G β * Real.exp (-Real.sqrt (2 : ℝ) * t)) - 1) y| +
                |iteratedDeriv j
                  (fun t : ℝ =>
                    (1 - (interfaceOrbit β).1 t) /
                      (H β * Real.exp (-Real.sqrt (2 * (β : ℝ)) * t)) - 1) y| ≤
                C * Real.exp (-δ * y)) :=
by
  obtain ⟨G, H, hpositive, hG, hH, _hweighted, hadditive⟩ :=
    GiantVortex.RightTailCanonicalCoefficients.exists_global_positive_continuous_coefficients_and_additive_jets
  apply GiantVortex.RightTailRelativeClosure.asymptotic_data_of_additive_jets G H hpositive hG hH
  simpa only [GiantVortex.RightTailCanonicalSharpForcing.magneticRate,
    GiantVortex.RightTailCanonicalInput.eta] using hadditive

end GiantVortex.Internal

end
