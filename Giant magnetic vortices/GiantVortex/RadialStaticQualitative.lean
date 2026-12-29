module

public import GiantVortex.RadialStaticStrict
public import GiantVortex.RadialStaticOrigin
public import GiantVortex.RadialStaticRadius
public import GiantVortex.RadialStaticJets
public import GiantVortex.RadialMinimizerSmoothness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Qualitative part of Proposition 2.1, conditional on a given radial
minimizer. The separate assertion of attainment is left open. -/

public section
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace GiantVortex.RadialStatic

/-- All the stated properties of any minimizer in the full radial class. -/
theorem qualitative_of_minimum {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ContDiffOn ℝ ∞ U.1 (Ioi 0) ∧ ContDiffOn ℝ ∞ U.2 (Ioi 0) ∧
    (∀ r ∈ Ioi (0 : ℝ),
      deriv (deriv U.1) r + r⁻¹ * deriv U.1 r =
        (n : ℝ) ^ 2 / r ^ 2 * U.2 r ^ 2 * U.1 r + β * U.1 r * (U.1 r ^ 2 - 1) ∧
      deriv (deriv U.2) r - r⁻¹ * deriv U.2 r = 2 * U.2 r * U.1 r ^ 2) ∧
    (∀ r ∈ Ioi (0 : ℝ), 0 < U.1 r ∧ U.1 r < 1 ∧ 0 < U.2 r ∧ U.2 r < 1 ∧
      0 < deriv U.1 r ∧ deriv U.2 r < 0) ∧
    (∃! c : ℝ, 0 < c ∧
      (fun r => U.1 r - c * r ^ n) =O[𝓝[>] 0] (fun r : ℝ => r ^ (n + 2))) ∧
    (∃! R : ℝ, 0 < R ∧
      (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u ∈ Ici (1 : ℝ),
      ∑ j ∈ Finset.range 3, (|iteratedDeriv j U.2 u| +
        |iteratedDeriv j (fun s => 1 - U.1 s) u|) ≤ C * Real.exp (-c * u)) := by
  obtain ⟨hφ, ha⟩ := RadialVariation.smoothness_of_minimum hn hU hmin
  have hs := strict_of_minimum hn hβ hU hmin
  have hcoef := scalar_expansion_of_minimum hn hβ hU hmin (fun r hr => (hs r hr).1)
  obtain ⟨c, hc, he⟩ := hcoef.exists
  refine ⟨hφ, ha, (RadialVariation.classical_equations_of_minimum hn hU hmin).2.2, hs,
    hcoef, magnetic_expansion hn hU hmin hc he, ?_⟩
  obtain ⟨q, K, hq, hK, hb⟩ := tail_of_minimum hn hβ hU hmin
  refine ⟨q, K, hq, hK, fun u hu => ?_⟩
  have hsub : deriv (fun s => 1 - U.1 s) = -deriv U.1 := deriv_const_sub' (f := U.1) 1
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_succ,
    iteratedDeriv_zero, hsub, deriv.neg, Pi.neg_apply, abs_neg] using hb u hu

end GiantVortex.RadialStatic
end
