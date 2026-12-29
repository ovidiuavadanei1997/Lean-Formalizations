module

public import GiantVortex.RadialSignedVariation
public import GiantVortex.IntegralQuarticVariation
import Mathlib.Tactic.Ring

/-! First variation of the actual radial energy at every minimizer of the
complete admissible class. No differential equation or pointwise strict
positivity is an input. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialVariation

theorem first_variation_on_interval {n : ℕ} {β a b : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} {ψ χ : ℝ → ℝ}
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (ha : 0 < a) (hab : a ≤ b)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Icc a b)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ Icc a b) :
    (∫ r in Ioi (0 : ℝ), 2 * ((n : ℝ) ^ 2 / (2 * r) * deriv U.2 r * deriv χ r +
      r * deriv U.1 r * deriv ψ r + (n : ℝ) ^ 2 / r *
        (U.2 r * χ r * U.1 r ^ 2 + U.2 r ^ 2 * U.1 r * ψ r) +
      β * r * U.1 r * (U.1 r ^ 2 - 1) * ψ r)) = 0 := by
  let E : ℝ → ℝ := fun r => (n : ℝ) ^ 2 / (2 * r) * deriv U.2 r ^ 2 +
    r * deriv U.1 r ^ 2 + (n : ℝ) ^ 2 / r * U.2 r ^ 2 * U.1 r ^ 2 +
    β / 2 * r * (1 - U.1 r ^ 2) ^ 2
  let A : ℝ → ℝ := fun r => 2 * ((n : ℝ) ^ 2 / (2 * r) * deriv U.2 r * deriv χ r +
    r * deriv U.1 r * deriv ψ r + (n : ℝ) ^ 2 / r *
      (U.2 r * χ r * U.1 r ^ 2 + U.2 r ^ 2 * U.1 r * ψ r) +
    β * r * U.1 r * (U.1 r ^ 2 - 1) * ψ r)
  let B : ℝ → ℝ := fun r => (n : ℝ) ^ 2 / (2 * r) * deriv χ r ^ 2 +
    r * deriv ψ r ^ 2 + (n : ℝ) ^ 2 / r *
      (χ r ^ 2 * U.1 r ^ 2 + 4 * U.2 r * χ r * U.1 r * ψ r + U.2 r ^ 2 * ψ r ^ 2) +
    β * r * (3 * U.1 r ^ 2 - 1) * ψ r ^ 2
  let C : ℝ → ℝ := fun r => 2 * ((n : ℝ) ^ 2 / r) *
    (χ r ^ 2 * U.1 r * ψ r + U.2 r * χ r * ψ r ^ 2) + 2 * β * r * U.1 r * ψ r ^ 3
  let D : ℝ → ℝ := fun r => (n : ℝ) ^ 2 / r * χ r ^ 2 * ψ r ^ 2 + β / 2 * r * ψ r ^ 4
  have he (t : ℝ) :
      (fun r : ℝ => (n : ℝ) ^ 2 / (2 * r) * (deriv (fun s => U.2 s + t * χ s) r) ^ 2 +
        r * (deriv (fun s => U.1 s + t * ψ s) r) ^ 2 +
        (n : ℝ) ^ 2 / r * (U.2 r + t * χ r) ^ 2 * (U.1 r + t * ψ r) ^ 2 +
        β / 2 * r * (1 - (U.1 r + t * ψ r) ^ 2) ^ 2) =ᵐ[volume.restrict (Ioi 0)]
      (fun r => E r + t * A r + t ^ 2 * B r + t ^ 3 * C r + t ^ 4 * D r) := by
    filter_upwards [perturb_deriv_eq_ae_positive t (fun a b ha hab => (hU.2.2.1 a b ha hab).1) hψ,
      perturb_deriv_eq_ae_positive t (fun a b ha hab => (hU.2.2.1 a b ha hab).2.1) hχ] with r hφ ha'
    rw [hφ, ha']
    dsimp only [E, A, B, C, D]
    ring
  have hI (t : ℝ) : IntegrableOn
      (fun r => E r + t * A r + t ^ 2 * B r + t ^ 3 * C r + t ^ 4 * D r) (Ioi 0) :=
    (signed_perturb_energy_integrable t hU ha hab hψ hcψ hsψ hχ hcχ hsχ).congr (he t)
  apply integral_linear_coefficient_eq_zero hI
  intro t
  rw [← integral_congr_ae (he t)]
  exact minimum_le_signed_perturb_on_interval t hU hmin ha hab hψ hcψ hsψ hχ hcχ hsχ

end GiantVortex.RadialVariation
end
