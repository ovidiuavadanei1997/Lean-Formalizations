module

public import GiantVortex.RadialMinimizerRegularity
public import GiantVortex.RadialReflectionDerivatives
public import GiantVortex.EmptyCoreHomogeneousEquation
public import GiantVortex.NonlinearLeftPolynomialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual reflected second-order equations before passing to finite jets.
Both derivatives are obtained from the full minimizer's interior regularity;
the nonlinear sources use the original physical pair. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

theorem physical_core_hasDerivAt_derivatives {n : ℕ} {β R x : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hx : x < R) :
    let Φ : ℝ → ℝ := fun η => U.1 (R - η)
    let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
    let G : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
    let H : ℝ → ℝ := fun η => Γ η - G η
    HasDerivAt (deriv Φ)
      (deriv Φ x / (R - x) + (G x ^ 2 - β) * Φ x +
        NonlinearLeft.scalarSource β (G x) (Φ x) (H x)) x ∧
    HasDerivAt (deriv H)
      (deriv H x / (R - x) + H x / (R - x) ^ 2 +
        NonlinearLeft.magneticSource (G x) (Φ x) (H x)) x := by
  intro Φ Γ G H
  obtain ⟨hφ, ha, heq⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  have hu : 0 < R - x := sub_pos.mpr hx
  have hφc : ContDiffAt ℝ 2 Φ x :=
    (hφ.contDiffAt (Ioi_mem_nhds hu)).comp x (contDiffAt_const.sub contDiffAt_id)
  have hΓc (y : ℝ) (hy : y < R) : ContDiffAt ℝ 2 Γ y :=
    (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) (sub_pos.mpr hy).ne').mul
      ((ha.contDiffAt (Ioi_mem_nhds (sub_pos.mpr hy))).comp y
        (contDiffAt_const.sub contDiffAt_id))
  have hs : deriv (deriv Φ) x - deriv Φ x / (R - x) =
      Γ x ^ 2 * Φ x + β * Φ x * (Φ x ^ 2 - 1) := by
    calc
      deriv (deriv Φ) x - deriv Φ x / (R - x) =
          deriv (deriv U.1) (R - x) + (R - x)⁻¹ * deriv U.1 (R - x) := by
        dsimp only [Φ]
        rw [RadialTranslationCalculus.deriv_deriv_reflect, deriv_comp_const_sub]
        ring
      _ = _ := by
        simpa only [Φ, Γ, mul_pow, div_pow] using (heq (R - x) hu).1
  have hsid : Γ x ^ 2 * Φ x + β * Φ x * (Φ x ^ 2 - 1) =
      (G x ^ 2 - β) * Φ x + NonlinearLeft.scalarSource β (G x) (Φ x) (H x) := by
    dsimp only [H, NonlinearLeft.scalarSource]
    ring
  rw [hsid] at hs
  have hφd : ContDiffAt ℝ 1 (deriv Φ) x := hφc.derivWithin (by norm_num)
  refine ⟨(hφd.differentiableAt (by norm_num)).hasDerivAt.congr_deriv
    (by linarith only [hs]), ?_⟩
  let Gp : ℝ → ℝ := fun η => (n : ℝ) / (R - η) ^ 2 + n / R ^ 2
  have hfirst (y : ℝ) (hy : y < R) : deriv H y = deriv Γ y - Gp y :=
    (((hΓc y hy).differentiableAt (by norm_num)).hasDerivAt.sub
      (EmptyCore.gauge_hasDerivAt (n : ℝ) R y (sub_pos.mpr hy).ne')).deriv
  have hΓeq := RadialTranslationCalculus.reflected_gauge_equation (n := (n : ℝ))
    ha hu (heq (R - x) hu).2
  have hΓeq' : deriv (deriv Γ) x = deriv Γ x / (R - x) + Γ x / (R - x) ^ 2 +
      2 * Γ x * Φ x ^ 2 := by
    calc
      deriv (deriv Γ) x = (R - x)⁻¹ * deriv Γ x + (R - x)⁻¹ ^ 2 * Γ x +
          2 * Γ x * Φ x ^ 2 := by linarith only [hΓeq]
      _ = _ := by simp only [div_eq_mul_inv, inv_pow]; ring
  have hΓd : ContDiffAt ℝ 1 (deriv Γ) x := (hΓc x hx).derivWithin (by norm_num)
  have hdiff : HasDerivAt (fun y => deriv Γ y - Gp y)
      (deriv (deriv Γ) x - (Gp x / (R - x) + G x / (R - x) ^ 2)) x :=
    (hΓd.differentiableAt (by norm_num)).hasDerivAt.sub
      (EmptyCore.gauge_jet_hasDerivAt (n : ℝ) R x hu.ne')
  have hHd : HasDerivAt (deriv H)
      (deriv (deriv Γ) x - (Gp x / (R - x) + G x / (R - x) ^ 2)) x := by
    apply hdiff.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact hfirst y hy
  apply hHd.congr_deriv
  rw [hΓeq', hfirst x hx]
  dsimp only [H, NonlinearLeft.magneticSource]
  ring

end GiantVortex.RadialCore
end
