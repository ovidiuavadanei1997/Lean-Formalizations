module

public import GiantVortex.RadialUniformMagneticSlope
public import GiantVortex.EmptyCoreHalfWindowBounds
import Mathlib.Tactic.Linarith

/-! Uniform empty-core background bounds for the actual radial minimizers. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem exists_uniform_physical_core_background_bound
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          (n : ℝ) / R ^ 2 ≤ 2 ∧
          ∀ K T : ℝ, 1 ≤ K → K < T → T ≤ R / 4 →
            ∀ x : Icc K T,
              |(n : ℝ) / (R - x) - n * (R - x) / R ^ 2| ≤ 6 * (1 + (x : ℝ)) := by
  obtain ⟨N, hN, hs⟩ := RadialCompactness.exists_uniform_magnetic_slope_cutoff
    J hJ 1 (by norm_num)
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin R
  have hν : Real.sqrt (β : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [β.property.2]⟩
  have hslope : 2 * ((n : ℝ) / R ^ 2) - Real.sqrt (β : ℝ) < 1 := by
    simpa only [mul_div_assoc] using (abs_lt.mp (hs ⟨β, hβ⟩ n hn U hU hmin)).2
  have hq : (n : ℝ) / R ^ 2 ≤ 2 := by linarith only [hslope, hν]
  refine ⟨hq, ?_⟩
  intro K T hK hKT hT x
  have hR : 2 ≤ R := by linarith only [hK, hKT, hT]
  obtain ⟨hzero, hupper⟩ := EmptyCore.half_window_gauge_bounds (η := (x : ℝ)) (Nat.cast_nonneg n)
    hR (by linarith only [hK, x.property.1])
    (by linarith only [hR, hT, x.property.2]) hq
  rw [abs_of_nonneg hzero]
  linarith only [hupper]

end GiantVortex.RadialCore
end
