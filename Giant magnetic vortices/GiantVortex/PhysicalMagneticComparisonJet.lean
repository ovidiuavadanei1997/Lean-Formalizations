module

public import GiantVortex.PhysicalCoreJetConstruction
public import GiantVortex.EmptyCoreCoefficientCalculus

/-! The magnetic remainder comparison is exactly the comparison of the full
physical magnetic first jet after the same background is added to the chart. -/

public section
namespace GiantVortex.RadialCore

theorem physical_magnetic_first_jet_difference {n : ℕ} {β R x : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hx : x < R) (h hp : ℝ) :
    let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
    let G : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
    let Gp : ℝ → ℝ := fun η => (n : ℝ) / (R - η) ^ 2 + n / R ^ 2
    let H : ℝ → ℝ := fun η => Γ η - G η
    Γ x - (G x + h) = H x - h ∧
      deriv Γ x - (Gp x + hp) = deriv H x - hp := by
  intro Γ G Gp H
  have hH : HasDerivAt H (deriv H x) x :=
    ((physical_core_contDiffAt hn hU hmin hx).2.differentiableAt (by norm_num)).hasDerivAt
  have hG : HasDerivAt G (Gp x) x :=
    EmptyCore.gauge_hasDerivAt (n : ℝ) R x (sub_pos.mpr hx).ne'
  have hΓ : (fun η => H η + G η) = Γ := by
    funext η
    dsimp only [H]
    ring
  have hderiv := (hH.fun_add hG).deriv
  rw [hΓ] at hderiv
  refine ⟨by dsimp only [H]; ring, ?_⟩
  rw [hderiv]
  ring

end GiantVortex.RadialCore
end
