module

public import GiantVortex.RadialWeakEquations
public import GiantVortex.WeightedWeakEquationRegularity
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! C² regularity and classical equations for every minimizer of the literal
radial energy over the full admissible class. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialVariation

theorem scalar_regularity_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ContDiffOn ℝ 2 U.1 (Ioi 0) ∧ ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y => y * deriv U.1 y)
        ((n : ℝ) ^ 2 / x * U.2 x ^ 2 * U.1 x +
          β * x * U.1 x * (U.1 x ^ 2 - 1)) x := by
  have hnz : ∀ x ∈ Ioi (0 : ℝ), x ≠ 0 := fun _ hx => ne_of_gt hx
  have hG : ContinuousOn (fun x => (n : ℝ) ^ 2 / x * U.2 x ^ 2 * U.1 x +
      β * x * U.1 x * (U.1 x ^ 2 - 1)) (Ioi 0) :=
    (((continuousOn_const.div continuousOn_id hnz).mul (hU.2.1.pow 2)).mul hU.1).add
      (((continuousOn_const.mul continuousOn_id).mul hU.1).mul
        ((hU.1.pow 2).sub continuousOn_const))
  have hp : LocallyIntegrableOn (fun x => x * deriv U.1 x) (Ioi 0) :=
    RadialH1Ordinary.locallyIntegrableOn_of_local_l2_positive fun a b ha hab =>
      continuous_mul_memLp_two_Icc continuousOn_id (hU.2.2.1 a b ha hab).2.2.2.1
  apply weighted_weak_equation_regularity
    (fun a b ha hab => (hU.2.2.1 a b ha hab).1)
    (fun a b ha hab => (hU.2.2.1 a b ha hab).2.2.2.1)
    contDiffOn_id hnz hG
  intro ψ hψ hc hs
  exact weak_identity_of_test_sum_zero hp (hG.locallyIntegrableOn measurableSet_Ioi)
    hψ hc hs (scalar_weak_equation_of_minimum hU hmin hψ hc hs)

theorem magnetic_regularity_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ContDiffOn ℝ 2 U.2 (Ioi 0) ∧ ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y => y⁻¹ * deriv U.2 y) (2 * U.2 x * U.1 x ^ 2 / x) x := by
  have hnz : ∀ x ∈ Ioi (0 : ℝ), x ≠ 0 := fun _ hx => ne_of_gt hx
  have hG : ContinuousOn (fun x => 2 * U.2 x * U.1 x ^ 2 / x) (Ioi 0) :=
    ((continuousOn_const.mul hU.2.1).mul (hU.1.pow 2)).div continuousOn_id hnz
  have hp : LocallyIntegrableOn (fun x => x⁻¹ * deriv U.2 x) (Ioi 0) :=
    RadialH1Ordinary.locallyIntegrableOn_of_local_l2_positive fun a b ha hab =>
      continuous_mul_memLp_two_Icc
        (continuousOn_id.inv₀ fun _ hx => ne_of_gt (lt_of_lt_of_le ha hx.1))
        (hU.2.2.1 a b ha hab).2.2.2.2.2
  apply weighted_weak_equation_regularity
    (fun a b ha hab => (hU.2.2.1 a b ha hab).2.1)
    (fun a b ha hab => (hU.2.2.1 a b ha hab).2.2.2.2.2)
    (contDiffOn_id.inv hnz) (fun x hx => inv_ne_zero (hnz x hx)) hG
  intro ψ hψ hc hs
  apply weak_identity_of_test_sum_zero hp (hG.locallyIntegrableOn measurableSet_Ioi) hψ hc hs
  simpa only [div_eq_mul_inv, mul_comm] using
    magnetic_weak_equation_of_minimum hn hU hmin hψ hc hs

theorem classical_equations_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ContDiffOn ℝ 2 U.1 (Ioi 0) ∧ ContDiffOn ℝ 2 U.2 (Ioi 0) ∧
      ∀ x ∈ Ioi (0 : ℝ),
        deriv (deriv U.1) x + x⁻¹ * deriv U.1 x =
          (n : ℝ) ^ 2 / x ^ 2 * U.2 x ^ 2 * U.1 x + β * U.1 x * (U.1 x ^ 2 - 1) ∧
        deriv (deriv U.2) x - x⁻¹ * deriv U.2 x = 2 * U.2 x * U.1 x ^ 2 := by
  obtain ⟨hφ, hφFlux⟩ := scalar_regularity_of_minimum hU hmin
  obtain ⟨ha, haFlux⟩ := magnetic_regularity_of_minimum hn hU hmin
  refine ⟨hφ, ha, ?_⟩
  intro x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hφD : HasDerivAt (deriv U.1) (deriv (deriv U.1) x) x :=
    ((hφ.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  have haD : HasDerivAt (deriv U.2) (deriv (deriv U.2) x) x :=
    ((ha.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  have hφEq := (hφFlux x hx).unique ((hasDerivAt_id' x).fun_mul hφD)
  have haEq := (haFlux x hx).unique (((hasDerivAt_id' x).inv hx0).fun_mul haD)
  simp only [Pi.inv_apply] at haEq
  constructor
  · field_simp at hφEq ⊢
    nlinarith only [hφEq]
  · field_simp at haEq ⊢
    nlinarith only [haEq]

end GiantVortex.RadialVariation
end
