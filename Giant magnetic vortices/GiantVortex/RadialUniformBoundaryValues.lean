module

public import GiantVortex.Frozen.QualitativeBoundaryV1
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! The certified sequential boundary theorem yields uniform value convergence for all actual minimizers. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCompactness

theorem exists_uniform_boundary_value_cutoff
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (M : ℝ) (hM : 0 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ (β : J) (n : ℕ) (hn : N ≤ n)
        (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β.1 U)
        (hmin : ∀ V, RadialAdmissible n β.1 V → radialEnergy n β.1 U ≤ radialEnergy n β.1 V),
        let R := radialMagneticRadius (hN.trans hn) β.1.property.1 hU hmin
        ∀ y ∈ Icc (-M) M,
          |U.1 (R + y) - (interfaceOrbit β.1).1 y| +
            |(n : ℝ) / (R + y) * U.2 (R + y) - (interfaceOrbit β.1).2 y| < ε := by
  classical
  by_contra h
  push Not at h
  choose βs ns hns Us hUs hmins hbad using fun j : ℕ => h (max 2 j) (le_max_left _ _)
  have hn : ∀ j, 2 ≤ ns j := fun j => (le_max_left 2 j).trans (hns j)
  have hninf : Tendsto ns atTop atTop := tendsto_atTop_mono
    (fun j => (le_max_right 2 j).trans (hns j)) tendsto_id
  obtain ⟨j, hj⟩ := (qualitative_boundary_convergence.2 J hJ
    (fun j => (βs j).1) (fun j => (βs j).property) ns hn hninf Us hUs hmins M hM ε hε).exists
  apply hbad j
  intro R y hy
  exact ((le_add_of_nonneg_right (abs_nonneg _)).trans
    (le_add_of_nonneg_right (abs_nonneg _))).trans_lt (hj y hy)

end GiantVortex.RadialCompactness
end
