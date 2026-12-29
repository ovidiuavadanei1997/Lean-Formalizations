module

public import GiantVortex.CanonicalCutoffCancellation
public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1

public section

open Set MeasureTheory

namespace GiantVortex.Internal

open PlanarEnergyLocal

theorem cutoff_cancellation_v1
    (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ β ∈ J,
      let h := fun y : ℝ =>
        densityH (β : ℝ) ((interfaceOrbit β).1 y)
          (deriv (interfaceOrbit β).1 y)
      let j := fun y : ℝ =>
        densityJ (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y)
      ∀ n : ℕ, 1 ≤ n →
      ∀ R : ℝ, 0 < R →
      ∀ M : ℝ, 1 ≤ M →
        |((n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 4 * (R - M) ^ 2 +
            R * (∫ y : ℝ in Ioi (-M), h y) +
            (∫ y : ℝ in Ioi (-M), y * h y)) -
          ((n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 4 * R ^ 2 +
            surfaceEnergy β * R)| ≤
          B + B * R * Real.exp (-c * M ^ 2) ∧
        |(-2 * (n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 2 * (R - M) ^ 2 +
            2 * R * (∫ y : ℝ in Ioi (-M), j y) +
            2 * (∫ y : ℝ in Ioi (-M), y * j y)) -
          (-2 * (n : ℝ) ^ 2 / R ^ 2 +
            (β : ℝ) / 2 * R ^ 2 +
            surfaceEnergy β * R)| ≤
          B + B * R * Real.exp (-c * M ^ 2) := by
  obtain ⟨c, B, hc, hB, hcut⟩ :=
    CutoffCancellationOrdinary.compact_interface_cutoff_cancellation J hJ
  refine ⟨c, B, hc, hB, ?_⟩
  intro β hβ
  dsimp only
  intro n hn R hR M hM
  have h := hcut β hβ n hn R hR M hM
  simpa only [(surfaceEnergy_characterization β).2] using h

end GiantVortex.Internal

end
