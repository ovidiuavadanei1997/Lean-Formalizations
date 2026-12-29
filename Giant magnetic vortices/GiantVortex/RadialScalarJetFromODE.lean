module

public import GiantVortex.RadialLangerGaussianInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional scalar jet estimate from the radial equation and a Langer envelope.
This ordinary bridge does not assert that a variational minimizer supplies its inputs. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem scalar_jet_of_radial_equation {φ a : ℝ → ℝ} {n β R L A c G B η : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) (hR : 4 ≤ R) (hL : 1 ≤ L)
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hG : 0 ≤ G) (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    (hφcap : ∀ r : ℝ, 0 < r → 0 ≤ φ r ∧ φ r ≤ 1)
    (heq : ∀ r : ℝ, 0 < r →
      deriv (deriv φ) r + r⁻¹ * deriv φ r =
        n ^ 2 / r ^ 2 * (a r) ^ 2 * φ r + β * φ r * ((φ r) ^ 2 - 1))
    (hGauss : ∀ r : ℝ, 0 < r → L ≤ R - r →
      Real.sqrt r * φ r ≤ A * Real.sqrt R * Real.exp (-c * (R - r) ^ 2))
    (hGamma : ∀ r ∈ Icc (R / 2) (R - L),
      |n / r * a r| ≤ G * (1 + (R - r)))
    (hη : η ∈ Icc L (R / 4)) :
    |φ (R - η)| + |deriv φ (R - η)| / (1 + η) ≤
      (8 + 8 * (G ^ 2 + B + 1)) * A * Real.exp (-c * η ^ 2) := by
  have hH : 0 ≤ G ^ 2 + B + 1 := by nlinarith only [sq_nonneg G, hβ0, hβB]
  have hAbs : ∀ r : ℝ, 0 < r → L ≤ R - r →
      |Real.sqrt r * φ r| ≤ A * Real.sqrt R * Real.exp (-c * (R - r) ^ 2) := by
    intro r hr hfar
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg r) (hφcap r hr).1)]
    exact hGauss r hr hfar
  have hLanger : ∀ r : ℝ, 0 < r →
      deriv (deriv (fun r => Real.sqrt r * φ r)) r =
        ((n / r * a r) ^ 2 + β * ((φ r) ^ 2 - 1) - 1 / (4 * r ^ 2)) *
          (Real.sqrt r * φ r) := by
    intro r hr
    apply langer_equation (P := fun s => (n / s * a s) ^ 2 + β * ((φ s) ^ 2 - 1)) hφ hr
    rw [heq r hr]
    simp only [mul_pow, div_pow]
    ring
  have hV : ∀ r ∈ Icc (R / 2) (R - L),
      |(n / r * a r) ^ 2 + β * ((φ r) ^ 2 - 1) - 1 / (4 * r ^ 2)| ≤
        (G ^ 2 + B + 1) * (1 + (R - r)) ^ 2 := by
    intro r hr
    have hr1 : 1 ≤ r := by linarith only [hR, hr.1]
    have ht1 : 1 ≤ 1 + (R - r) := by linarith only [hL, hr.2]
    have hcap := hφcap r (by linarith only [hr1])
    exact langer_coefficient_abs_le hr1 ht1 hβ0 hβB hcap.1 hcap.2 hG (hGamma r hr)
  exact scalar_jet_of_langer_gaussian hφ hR hL hA hc hH hAbs hLanger hV hη

end GiantVortex.RadialCore
end
