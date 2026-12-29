module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Asymptotics.Defs
import GiantVortex.RadialDirectAttainment
import GiantVortex.RadialStaticQualitative

/-! The minimizer supplied by the direct method and the assertions for
an arbitrary minimizer have the same energy, class and parameter range. -/

public section
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace GiantVortex.Internal

theorem radial_minimizer_exists_v1 :
    ∀ n : ℕ, 1 ≤ n → ∀ β : ℝ, 0 < β →
    (∃ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U ∧
      ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) ∧
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
    (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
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
        |iteratedDeriv j (fun s => 1 - U.1 s) u|) ≤ C * Real.exp (-c * u)) :=
by
  intro n hn β hβ
  exact ⟨RadialDirect.attainment hn hβ, fun _ hU hmin =>
    RadialStatic.qualitative_of_minimum hn hβ hU hmin⟩

end GiantVortex.Internal
end
