module

public import GiantVortex.PhysicalLangerForcing
public import GiantVortex.RadialWronskianIntegral
public import GiantVortex.EmptyCoreFrobenius

/-! The genuine physical-vortex Wronskian differential identity. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem physical_wronskian_hasDerivAt_of_minimum
    {n : ℕ} {β R r : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : R ≠ 0) (hr : 0 < r) :
    let γ₀ := (n : ℝ) / r - n * r / R ^ 2
    let H := (n : ℝ) / r * U.2 r - γ₀
    let ψ : ℝ → ℝ := fun s => Real.sqrt s * U.1 s
    let d := RadialFrobenius.branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4)
      ((n : ℝ) ^ 2 / (4 * R ^ 4))
    HasDerivAt (fun s => deriv ψ s * d s - ψ s * deriv d s)
      ((2 * γ₀ * H + H ^ 2 + β * U.1 r ^ 2) * ψ r * d r) r := by
  intro γ₀ H ψ d
  obtain ⟨hφ, _, _⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  exact wronskian_hasDerivAt_forcing
    (langer_hasDerivAt hr (((hφ.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hr)).hasDerivAt)).differentiableAt.hasDerivAt
    (langer_forcing_hasDerivAt_of_minimum hn hU hmin hr)
    (RadialFrobenius.branch_hasDerivAt n _ _ hr)
    (EmptyCore.branch_empty_core_deriv_hasDerivAt n R β hR hr)

end GiantVortex.RadialCore
end
