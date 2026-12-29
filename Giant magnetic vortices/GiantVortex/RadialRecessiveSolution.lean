module

public import GiantVortex.RadialInwardLanger
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The genuine minimizer solution of the finite radial Weber equation. -/

public section
open Set
namespace GiantVortex.RadialFiniteWeber

/-- The inward Langer transform of the full radial minimizer solves the true
scalar equation, including its nonlinear scalar coefficient. -/
theorem inward_langer_ode_of_minimum {n : ℕ} {β R η : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hη : η < R)
    (hp : 0 < Real.sqrt (((n : ℝ) / (R - η) * U.2 (R - η)) ^ 2 -
      β - 1 / (4 * (R - η) ^ 2))) :
    let Φ : ℝ → ℝ := fun t => U.1 (R - t)
    let Γ : ℝ → ℝ := fun t => (n : ℝ) / (R - t) * U.2 (R - t)
    let p : ℝ → ℝ := fun t => Real.sqrt (Γ t ^ 2 - β - 1 / (4 * (R - t) ^ 2))
    let Ψ : ℝ → ℝ := fun t => Real.sqrt (R - t) * Φ t
    deriv (deriv Ψ) η = (p η ^ 2 + β * Φ η ^ 2) * Ψ η := by
  obtain ⟨hφ, _, heq⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  have hradial : deriv (deriv U.1) (R - η) + (R - η)⁻¹ * deriv U.1 (R - η) =
      ((n : ℝ) ^ 2 / (R - η) ^ 2 * U.2 (R - η) ^ 2 + β * (U.1 (R - η) ^ 2 - 1)) * U.1 (R - η) := by
    convert (heq (R - η) (sub_pos.mpr hη)).1 using 1; ring
  have hcalc := inward_langer_equation
    (P := fun r => (n : ℝ) ^ 2 / r ^ 2 * U.2 r ^ 2 + β * (U.1 r ^ 2 - 1)) hφ hη hradial
  dsimp only
  rw [Real.sq_sqrt (Real.sqrt_pos.mp hp).le]
  convert hcalc using 1; simp only [mul_pow, div_pow]; ring

/-- The true inward Langer solution has the required closed-window regularity,
ODE and first jet, including both endpoints. -/
theorem inward_langer_closed_of_minimum {n : ℕ} {β R L T : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hLT : L < T) (hTR : T < R)
    (hp : ∀ η ∈ Icc L T, 0 < Real.sqrt (((n : ℝ) / (R - η) * U.2 (R - η)) ^ 2 -
      β - 1 / (4 * (R - η) ^ 2))) :
    let I := Icc L T
    let Φ : ℝ → ℝ := fun t => U.1 (R - t)
    let Γ : ℝ → ℝ := fun t => (n : ℝ) / (R - t) * U.2 (R - t)
    let p : ℝ → ℝ := fun t => Real.sqrt (Γ t ^ 2 - β - 1 / (4 * (R - t) ^ 2))
    let Ψ : ℝ → ℝ := fun t => Real.sqrt (R - t) * Φ t
    ContDiffOn ℝ 2 Ψ I ∧ ∀ η ∈ I,
      derivWithin (derivWithin Ψ I) I η = (p η ^ 2 + β * Φ η ^ 2) * Ψ η ∧
      derivWithin Ψ I η = Real.sqrt (R - η) * deriv Φ η -
        Φ η / (2 * Real.sqrt (R - η)) := by
  obtain ⟨hφ, _, _⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  have hΨ := inward_langer_contDiffOn R hφ
  refine ⟨hΨ.mono (fun η hη => hη.2.trans_lt hTR), ?_⟩
  intro η hη
  obtain ⟨hfirst, hsecond⟩ := closed_jets_eq_deriv hLT hTR hΨ η hη
  exact ⟨hsecond.trans (inward_langer_ode_of_minimum hn hU hmin
    (hη.2.trans_lt hTR) (hp η hη)),
    hfirst.trans (inward_langer_deriv hφ (hη.2.trans_lt hTR))⟩

end GiantVortex.RadialFiniteWeber
end
