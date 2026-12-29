module

public import GiantVortex.Frozen.CoarseRadiusLocalizationV1
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Coarse localization gives convergence of the magnetic slope for arbitrary
cofinal degrees and full minimizers with a convergent bounded coupling. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCompactness

theorem tendsto_magnetic_slope_of_degrees
    (J : Set (Ioi (0 : ℝ))) (hJ : IsCompact J) (hJord : OrdConnected J)
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (βs : ℕ → Ioi (0 : ℝ)) (hβJ : ∀ j, βs j ∈ J)
    (β : ℝ) (hβ : Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 β))
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (βs j) (U j))
    (hmin : ∀ j, ∀ V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V) :
    Tendsto (fun j => 2 * (n j : ℝ) /
      (radialMagneticRadius (hn j) (βs j).property (hU j) (hmin j)) ^ 2)
      atTop (𝓝 (Real.sqrt β)) := by
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property (hU j) (hmin j)
  have herror : Tendsto (fun j => 2 * (n j : ℝ) / R j ^ 2 - Real.sqrt (βs j : ℝ)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,_hN,hbound⟩ := coarse_radius_localization J hJ hJord ε hε
    filter_upwards [hninf.eventually (eventually_ge_atTop N)] with j hj
    simpa only [Real.dist_eq,sub_zero,R] using
      (hbound (βs j) (hβJ j) (n j) hj (U j) (hU j) (hmin j)).2
  have hsqrt := (Real.continuous_sqrt.tendsto β).comp hβ
  simpa only [sub_add_cancel,zero_add,Function.comp_def] using herror.add hsqrt

end GiantVortex.RadialCompactness
end
