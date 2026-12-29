module

public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1
public import Mathlib.Topology.Order.Compact
import GiantVortex.UniformPlanarDensityMoments
import Mathlib.Tactic.Linarith

/-! Compact-family bound for the renormalized surface energy in Theorem 1.1.
The absolute first moment controls both tails beyond the unit interval. -/

public section
open Set MeasureTheory
namespace GiantVortex.MainExpansion
open PlanarEnergyIntegrability UniformPlanarDensity

private theorem mass_of_moment {q : ℝ → ℝ} {M C : ℝ}
    (hi : Integrable q) (hn : ∀ y, 0 ≤ q y)
    (hm : Integrable (fun y : ℝ => |y| * q y))
    (hc : (∫ y : ℝ, |y| * q y) ≤ C)
    (hb : ∀ y ∈ Icc (-1 : ℝ) 1, q y ≤ M) :
    (∫ y : ℝ, q y) ≤ C + ∫ y : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => M) y := by
  let g : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (fun _ => M)
  have hg : Integrable g := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact integrableOn_const measure_Icc_lt_top.ne
  refine (integral_mono hi (hm.add hg) ?_).trans ?_
  · intro y
    change q y ≤ |y| * q y + (Icc (-1 : ℝ) 1).indicator (fun _ => M) y
    by_cases h : y ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem h]
      exact (hb y h).trans (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (hn _)))
    rw [indicator_of_notMem h, add_zero]
    have h1 : 1 ≤ |y| := le_of_not_ge (fun h' => h (abs_le.mp h'))
    exact le_mul_of_one_le_left (hn y) h1
  · simp only [Pi.add_apply, integral_add hm hg]
    exact add_le_add_left hc _

theorem compact_surface_bound (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ S : ℝ, 0 < S ∧ ∀ β ∈ J, |surfaceEnergy β| ≤ S := by
  have hc : IsCompact (closure J) := hJ.closure
  obtain ⟨_, C, _, hC, hq⟩ := compact_renormalized_density_moment_and_left_mass_bounds J hc
  obtain ⟨M, _, hM⟩ := compact_middle_renormalized_density_bound J hc
  let L : ℝ := ∫ y : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => M) y
  refine ⟨C + |L|, add_pos_of_pos_of_nonneg hC (abs_nonneg _), ?_⟩
  intro β hβ
  obtain ⟨hi, hm, hb, _⟩ := hq β hβ
  have hmass := mass_of_moment hi (fun _ => add_nonneg
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) hm hb (hM β hβ)
  rw [(surfaceEnergy_characterization β).2, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (canonical_renormalized_integrability β).2.2.1.norm hi ?_).trans
    (hmass.trans (add_le_add_right (le_abs_self L) C)))
  intro y
  simp only [Real.norm_eq_abs]
  exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))

end GiantVortex.MainExpansion
end
