module

public import GiantVortex.CHMOGlobalExistence
public import GiantVortex.InterfaceScaling
public import GiantVortex.InterfaceHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

public section

open Set Filter
open scoped Topology

namespace GiantVortex

/-- Actual interface existence, all seven strict signs and the Hamiltonian.
The only inputs are the source parameter and its two strict bounds. This
ordinary implementation result does not assert arbitrary-competitor uniqueness. -/
theorem exists_interface_solution_with_signs (β : ℝ) (hβ₀ : 0 < β) (hβ₄ : β < 4) :
    ∃ U : (ℝ → ℝ) × (ℝ → ℝ),
      InterfaceSolution ⟨β, hβ₀, hβ₄⟩ U ∧
      (∀ y : ℝ,
        0 < U.1 y ∧ U.1 y < 1 ∧ 0 < deriv U.1 y ∧
        0 < U.2 y ∧ -Real.sqrt β < deriv U.2 y ∧ deriv U.2 y < 0 ∧
        0 < deriv (deriv U.2) y) ∧
      (∀ y : ℝ,
        (deriv U.1 y) ^ 2 + (1 / 2 : ℝ) * (deriv U.2 y) ^ 2 =
          U.2 y ^ 2 * U.1 y ^ 2 + (β / 2) * (1 - U.1 y ^ 2) ^ 2) := by
  let κ : ℝ := Real.sqrt (β / 2)
  have hkpos : 0 < κ := Real.sqrt_pos.mpr (by linarith only [hβ₀])
  have hkbound : κ < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by linarith only [hβ₀]) (by linarith only [hβ₄])
  have hksq : κ ^ 2 = β / 2 := Real.sq_sqrt (by linarith only [hβ₀])
  obtain ⟨Ψ, A, hΨ, hA, hode, hΨleft, hAleft, hΨright, _, hAaffine, hs⟩ :=
    CHMO.exists_normalized_chmo κ hkpos hkbound
  let U : (ℝ → ℝ) × (ℝ → ℝ) :=
    ((fun y => Ψ (-Real.sqrt 2 * y)), (fun y => Real.sqrt β * A (-Real.sqrt 2 * y)))
  have hU : InterfaceSolution ⟨β, hβ₀, hβ₄⟩ U :=
    interfaceSolution_of_normalized_chmo ⟨β, hβ₀, hβ₄⟩ Ψ A hΨ hA
      (fun x => by simpa only [hksq] using (hode x).1)
      (fun x => (hode x).2) hΨleft hAleft hΨright hAaffine
  have hs₂ : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ₀
  have hφd (y : ℝ) : deriv U.1 y = deriv Ψ (-Real.sqrt 2 * y) * (-Real.sqrt 2) := by
    simpa only [U, Function.comp_def, id_eq, mul_one] using
      (((hΨ.differentiable (by norm_num) _).hasDerivAt).comp y
        ((hasDerivAt_id y).const_mul (-Real.sqrt 2))).deriv
  have hγd (y : ℝ) : deriv U.2 y =
      Real.sqrt β * (deriv A (-Real.sqrt 2 * y) * (-Real.sqrt 2)) := by
    simpa only [U, Function.comp_def, id_eq, mul_one] using
      ((((hA.differentiable (by norm_num) _).hasDerivAt).comp y
        ((hasDerivAt_id y).const_mul (-Real.sqrt 2))).const_mul (Real.sqrt β)).deriv
  have hsigns : ∀ y : ℝ,
      0 < U.1 y ∧ U.1 y < 1 ∧ 0 < deriv U.1 y ∧
      0 < U.2 y ∧ -Real.sqrt β < deriv U.2 y ∧ deriv U.2 y < 0 ∧
      0 < deriv (deriv U.2) y := by
    intro y
    have hy := hs (-Real.sqrt 2 * y)
    have hφpos : 0 < U.1 y := hy.1
    have hγpos : 0 < U.2 y := mul_pos hsβ hy.2.2.2.1
    have hφprime : 0 < deriv U.1 y := by
      rw [hφd]
      exact mul_pos_of_neg_of_neg hy.2.2.1 (neg_neg_of_pos hs₂)
    have hγprime : deriv U.2 y < 0 := by
      rw [hγd]
      exact mul_neg_of_pos_of_neg hsβ
        (mul_neg_of_pos_of_neg hy.2.2.2.2.1 (neg_neg_of_pos hs₂))
    have hγlower : -Real.sqrt β < deriv U.2 y := by
      have hp := (lt_div_iff₀ hs₂).mp hy.2.2.2.2.2
      have hp' := mul_lt_mul_of_pos_left hp hsβ
      rw [hγd]
      nlinarith only [hp']
    have hγsecond : 0 < deriv (deriv U.2) y := by
      rw [hU.2.2.2.1 y]
      exact mul_pos (mul_pos (by norm_num) hγpos) (sq_pos_of_pos hφpos)
    exact ⟨hφpos, hy.2.1, hφprime, hγpos, hγlower, hγprime, hγsecond⟩
  refine ⟨U, hU, hsigns, ?_⟩
  intro y
  have hh := Interface.hamiltonian_zero_of_monotone_solution hU
    (fun x => (hsigns x).2.2.1.le)
    (fun x => (hsigns x).2.2.2.2.2.1.le)
    (fun x => (hsigns x).2.2.2.2.2.2.le) y
  dsimp only [Interface.hamiltonian] at hh
  linarith only [hh]

end GiantVortex

end
