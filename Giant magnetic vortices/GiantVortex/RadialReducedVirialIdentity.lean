module

public import GiantVortex.RadialMinimizerScalingVirial
public import GiantVortex.RadialMagneticEnergyIdentity
import Mathlib.Tactic.Linarith

/-! Exact cancellation of the magnetic energy in the minimizer virial. -/

public section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace GiantVortex.RadialScalingOrdinary

theorem coupling_potential_identity_of_radius {n : ℕ} (hn : 2 ≤ n)
    (β : Ioo (0 : ℝ) 4) {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    {R : ℝ} (hR : 0 < R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    (∫ r in Ioi (0 : ℝ), (n : ℝ) ^ 2 / r * U.2 r ^ 2 * U.1 r ^ 2 +
      (β : ℝ) / 2 * r * (1 - U.1 r ^ 2) ^ 2) = (n : ℝ) ^ 2 / R ^ 2 := by
  have hv := virial_identity_of_minimum (Nat.le_trans (by decide) hn) β hU hmin
  have hm := RadialMagnetic.magnetic_coupling_identity_of_minimum hn β.property.1 hU hmin hR hE
  obtain ⟨_, _, _, _, _, _, _, _, hM, _, hC, hP⟩ := hU
  rw [integral_add hM hC, hv] at hm
  rw [integral_add hC hP]
  linarith only [hm]

end GiantVortex.RadialScalingOrdinary
end
