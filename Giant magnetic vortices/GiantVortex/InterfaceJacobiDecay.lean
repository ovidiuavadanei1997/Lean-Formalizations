module

public import GiantVortex.TailDerivativeDecay
public import GiantVortex.InterfaceJacobiBasics
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Actual raw Jacobi derivative decay. Right-tail coefficients are produced
from the same characterized canonical orbit. The generic tail results require
only the actual classical equations and two value limits, with no supplied
curvature, velocity limit, bound or constructed-mode condition. -/

public section

open Filter Set
open scoped Topology

namespace GiantVortex.InterfaceJacobiDecay

private theorem background_right_limits (β : Set.Ioo (0 : ℝ) 4) :
    Tendsto (interfaceOrbit β).1 atTop (𝓝 1) ∧
      Tendsto (interfaceOrbit β).2 atTop (𝓝 0) := by
  have hBVP : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 (interfaceOrbit β)).mpr rfl
  obtain ⟨_, _, _, _, _, _, hΦ, hΓ⟩ := hBVP
  exact ⟨hΦ, hΓ⟩

/-- The actual tail equations and value limits produce both curvature limits.
No derivative endpoint or coefficient bound is an input. -/
theorem second_derivative_limits_on_Ioi (β : Set.Ioo (0 : ℝ) 4)
    (U : (ℝ → ℝ) × (ℝ → ℝ)) (S : ℝ)
    (_hξ : ContDiffOn ℝ 2 U.1 (Ioi S)) (_hψ : ContDiffOn ℝ 2 U.2 (Ioi S))
    (hodeξ : ∀ y : ℝ, S < y →
      deriv (deriv U.1) y =
        ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) *
          U.1 y + 2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * U.2 y)
    (hodeψ : ∀ y : ℝ, S < y →
      deriv (deriv U.2) y =
        4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * U.1 y +
          2 * (interfaceOrbit β).1 y ^ 2 * U.2 y)
    (hξ : Tendsto U.1 atTop (𝓝 0)) (hψ : Tendsto U.2 atTop (𝓝 0)) :
    Tendsto (deriv (deriv U.1)) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv U.2)) atTop (𝓝 0) := by
  obtain ⟨hΦ, hΓ⟩ := background_right_limits β
  have hpot := (hΓ.pow 2).add
    ((((hΦ.pow 2).const_mul 3).sub_const 1).const_mul (β : ℝ))
  have hrightξ : Tendsto (fun y : ℝ =>
      ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) *
        U.1 y + 2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * U.2 y)
      atTop (𝓝 0) := by
    convert (hpot.mul hξ).add (((hΓ.const_mul 2).mul hΦ).mul hψ) using 1 <;> norm_num
  have hrightψ : Tendsto (fun y : ℝ =>
      4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * U.1 y +
        2 * (interfaceOrbit β).1 y ^ 2 * U.2 y) atTop (𝓝 0) := by
    convert (((hΓ.const_mul 4).mul hΦ).mul hξ).add
      (((hΦ.pow 2).const_mul 2).mul hψ) using 1 <;> norm_num
  constructor
  · apply (tendsto_congr' ?_).mpr hrightξ
    filter_upwards [eventually_gt_atTop S] with y hy
    exact hodeξ y hy
  · apply (tendsto_congr' ?_).mpr hrightψ
    filter_upwards [eventually_gt_atTop S] with y hy
    exact hodeψ y hy

/-- Every actual classical tail pair with value decay has velocity decay.
All tail hypotheses are the literal local equations/regularity and values. -/
theorem derivative_limits_on_Ioi (β : Set.Ioo (0 : ℝ) 4)
    (U : (ℝ → ℝ) × (ℝ → ℝ)) (S : ℝ)
    (hξ : ContDiffOn ℝ 2 U.1 (Ioi S)) (hψ : ContDiffOn ℝ 2 U.2 (Ioi S))
    (hodeξ : ∀ y : ℝ, S < y →
      deriv (deriv U.1) y =
        ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) *
          U.1 y + 2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * U.2 y)
    (hodeψ : ∀ y : ℝ, S < y →
      deriv (deriv U.2) y =
        4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * U.1 y +
          2 * (interfaceOrbit β).1 y ^ 2 * U.2 y)
    (hvalueξ : Tendsto U.1 atTop (𝓝 0)) (hvalueψ : Tendsto U.2 atTop (𝓝 0)) :
    Tendsto (deriv U.1) atTop (𝓝 0) ∧ Tendsto (deriv U.2) atTop (𝓝 0) := by
  obtain ⟨hsecondξ, hsecondψ⟩ :=
    second_derivative_limits_on_Ioi β U S hξ hψ hodeξ hodeψ hvalueξ hvalueψ
  exact ⟨Calculus.tendsto_deriv_zero_of_tendsto_of_second_deriv_zero_on_Ioi
      U.1 0 S hξ hvalueξ hsecondξ,
    Calculus.tendsto_deriv_zero_of_tendsto_of_second_deriv_zero_on_Ioi
      U.2 0 S hψ hvalueψ hsecondψ⟩

/-- In particular every literal global raw competitor has both velocity limits. -/
theorem derivative_limits {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceJacobiSolution β U)
    (hξ : Tendsto U.1 atTop (𝓝 0)) (hψ : Tendsto U.2 atTop (𝓝 0)) :
    Tendsto (deriv U.1) atTop (𝓝 0) ∧ Tendsto (deriv U.2) atTop (𝓝 0) :=
  derivative_limits_on_Ioi β U 0 hU.1.contDiffOn hU.2.1.contDiffOn
    (fun y _ => hU.2.2.1 y) (fun y _ => hU.2.2.2 y) hξ hψ

/-- The entire actual four-state tends to zero, with the source coordinate order. -/
theorem state_limit {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceJacobiSolution β U)
    (hξ : Tendsto U.1 atTop (𝓝 0)) (hψ : Tendsto U.2 atTop (𝓝 0)) :
    Tendsto (fun y => ![U.1 y, U.2 y, deriv U.1 y, deriv U.2 y])
      atTop (𝓝 (0 : Fin 4 → ℝ)) := by
  obtain ⟨hdξ, hdψ⟩ := derivative_limits hU hξ hψ
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact hξ
  · exact hψ
  · exact hdξ
  · exact hdψ

/-- A literal raw right-decaying state is bounded on each entire closed tail;
the finite prefix is controlled by its actual C2 continuity. -/
theorem state_bounded_on_Ici {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceJacobiSolution β U)
    (hξ : Tendsto U.1 atTop (𝓝 0)) (hψ : Tendsto U.2 atTop (𝓝 0)) (Y : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, Y ≤ y →
      ‖(![U.1 y, U.2 y, deriv U.1 y, deriv U.2 y] : Fin 4 → ℝ)‖ ≤ M := by
  have hlim := state_limit hU hξ hψ
  have hc : Continuous (fun y => (![U.1 y, U.2 y, deriv U.1 y, deriv U.2 y] : Fin 4 → ℝ)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (InterfaceJacobiBasics.hasDerivAt_cauchy hU y).continuousAt
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlim) 1 (by norm_num))
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc Y (max Y A))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _), ?_⟩
  intro y hyY
  by_cases hy : y ≤ max Y A
  · exact (hC y ⟨hyY, hy⟩).trans (le_max_left _ _)
  · have hyA : A ≤ y := (le_max_right Y A).trans (not_le.mp hy).le
    have hbound : ‖(![U.1 y, U.2 y, deriv U.1 y, deriv U.2 y] : Fin 4 → ℝ)‖ ≤ 1 := by
      simpa only [dist_zero_right] using (hA y hyA).le
    exact hbound.trans (le_max_right _ _)

end GiantVortex.InterfaceJacobiDecay

end
