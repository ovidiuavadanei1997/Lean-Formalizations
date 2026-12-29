module

public import GiantVortex.RadialLangerCalculus
public import GiantVortex.RadialMinimizerRegularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The actual physical scalar equation split into the empty-core operator and nonlinear forcing. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem langer_forcing_hasDerivAt_of_minimum
    {n : ℕ} {β R r : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hr : 0 < r) :
    let γ₀ := (n : ℝ) / r - n * r / R ^ 2
    let H := (n : ℝ) / r * U.2 r - γ₀
    let ψ : ℝ → ℝ := fun s => Real.sqrt s * U.1 s
    HasDerivAt (deriv ψ)
      ((γ₀ ^ 2 - β - 1 / (4 * r ^ 2)) * ψ r +
        (2 * γ₀ * H + H ^ 2 + β * U.1 r ^ 2) * ψ r) r := by
  intro γ₀ H ψ
  obtain ⟨hφ, _, hEq⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  have hψ : ContDiffOn ℝ 2 ψ (Ioi 0) :=
    (contDiffOn_id.sqrt (fun s hs => ne_of_gt hs)).mul hφ
  apply ((hψ.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn_one.differentiableAt
    (Ioi_mem_nhds hr)).hasDerivAt.congr_deriv
  rw [langer_second_deriv hφ hr, eq_sub_of_add_eq (hEq r hr).1]
  dsimp only [ψ, H]
  field_simp [hr.ne', (Real.sqrt_pos.mpr hr).ne']
  rw [Real.sq_sqrt hr.le]
  ring

end GiantVortex.RadialCore
end
