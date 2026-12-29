module

public import GiantVortex.InterfaceUniformDerivativeBounds
public import GiantVortex.InterfaceParameterWindow
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
import Mathlib.Tactic.Linarith

/-! Uniform left-tail Gaussian envelopes for the actual canonical scalar graph. -/

public section
open Set
namespace GiantVortex.InterfaceScalarTail

theorem exists_uniform_scalar_graph_gaussian (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ β : J, ∀ η : ℝ, 1 ≤ η →
      |(1 + η ^ 2) * (interfaceOrbit β.1).1 (-η)| ≤
        C * (1 + η) ^ 2 * Real.exp (-c * η ^ 2) ∧
      |deriv (deriv (interfaceOrbit β.1).1) (-η)| ≤
        C * (1 + η) ^ 2 * Real.exp (-c * η ^ 2) := by
  obtain ⟨b, a, hb, ha, hba, hbJ⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  obtain ⟨c, hc, horders⟩ := InterfaceUniformDerivativeBounds.exists_uniform_derivative_bounds
    J (fun β => β.1) (fun β => interfaceOrbit β.1) hb ha hba
    (fun β => hbJ β.1 (subset_closure β.property))
    (fun β => ((interfaceOrbit_characterization β.1).1 _).mpr rfl)
  obtain ⟨C₀, hC₀, h₀⟩ := horders 0
  obtain ⟨C₂, hC₂, h₂⟩ := horders 2
  refine ⟨c, hc, C₀ + C₂, add_pos hC₀ hC₂, ?_⟩
  intro β η hη
  have hv : |(interfaceOrbit β.1).1 (-η)| ≤ C₀ * Real.exp (-c * η ^ 2) := by
    simpa only [iteratedDeriv_zero, neg_sq] using
      (le_add_of_nonneg_right (abs_nonneg _)).trans ((h₀ β).1 (-η) (neg_le_neg hη))
  have hz : |deriv (deriv (interfaceOrbit β.1).1) (-η)| ≤ C₂ * Real.exp (-c * η ^ 2) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_one, neg_sq] using
      (le_add_of_nonneg_right (abs_nonneg _)).trans ((h₂ β).1 (-η) (neg_le_neg hη))
  have hw : (1 + η ^ 2) * C₀ ≤ (C₀ + C₂) * (1 + η) ^ 2 := by
    nlinarith only [mul_nonneg hC₀.le (zero_le_one.trans hη),
      mul_nonneg hC₂.le (sq_nonneg (1 + η))]
  have hw₂ : C₂ ≤ (C₀ + C₂) * (1 + η) ^ 2 :=
    (le_add_of_nonneg_left hC₀.le).trans (le_mul_of_one_le_right (add_pos hC₀ hC₂).le
      (by nlinarith only [hη, sq_nonneg η]))
  refine ⟨?_, hz.trans (mul_le_mul_of_nonneg_right hw₂ (Real.exp_pos _).le)⟩
  simpa only [abs_mul, abs_of_nonneg (add_nonneg zero_le_one (sq_nonneg η)), mul_assoc] using
    (mul_le_mul_of_nonneg_left hv (add_nonneg zero_le_one (sq_nonneg η))).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hw (Real.exp_pos (-c * η ^ 2)).le)

end GiantVortex.InterfaceScalarTail
end
