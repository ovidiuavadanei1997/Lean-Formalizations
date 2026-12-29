module

public import GiantVortex.RadialDeepCoreIntervalBounds
public import GiantVortex.RadialDeepCoreLangerInterpolation
public import GiantVortex.RadialHalfRadiusLangerCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deep-core scalar interpolation from the literal radial equation. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem langer_equation_of_radial_scalar_equation
    {φ a : ℝ → ℝ} {n β r : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) (hr : 0 < r)
    (heq : deriv (deriv φ) r + r⁻¹ * deriv φ r =
      n ^ 2 / r ^ 2 * (a r) ^ 2 * φ r + β * φ r * ((φ r) ^ 2 - 1)) :
    deriv (deriv (fun s => Real.sqrt s * φ s)) r =
      ((n / r * a r) ^ 2 + β * ((φ r) ^ 2 - 1) - 1 / (4 * r ^ 2)) *
        (Real.sqrt r * φ r) := by
  apply langer_equation (P := fun s => (n / s * a s) ^ 2 + β * ((φ s) ^ 2 - 1)) hφ hr
  rw [heq]
  simp only [mul_pow, div_pow]
  ring

theorem deep_core_scalar_jet_of_radial_equation
    {φ a : ℝ → ℝ} {n β R L A c B u : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hn : 2 ≤ n) (hR : 4 ≤ R) (hRn : R ≤ n)
    (hL : 1 ≤ L) (hfar : 4 * L ≤ R)
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    (hφcap : ∀ r : ℝ, 0 < r → 0 ≤ φ r ∧ φ r ≤ 1)
    (hacap : ∀ r : ℝ, 0 < r → 0 ≤ a r ∧ a r ≤ 1)
    (heq : ∀ r : ℝ, 0 < r →
      deriv (deriv φ) r + r⁻¹ * deriv φ r =
        n ^ 2 / r ^ 2 * (a r) ^ 2 * φ r + β * φ r * ((φ r) ^ 2 - 1))
    (hGauss : ∀ r : ℝ, 0 < r → L ≤ R - r →
      Real.sqrt r * φ r ≤ A * Real.sqrt R * Real.exp (-c * (R - r) ^ 2))
    (hu : u ∈ Icc (1 : ℝ) (3 * R / 4)) :
    |φ u| + |deriv φ u| ≤
      (18 + 2 * B) * n * Real.sqrt R * A * Real.exp (-c * R ^ 2 / 16) := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu.1
  have hn0 : 0 ≤ n := (by norm_num : (0 : ℝ) ≤ 2).trans hn
  have hR0 : 0 ≤ R := by linarith only [hL, hfar]
  have hun : u ≤ n := (show u ≤ R by linarith only [hu.2, hR]).trans hRn
  have ht : 1 ≤ n / u := (le_div_iff₀ hu0).mpr (by simpa only [one_mul] using hun)
  let H : ℝ := (2 : ℝ) ^ 2 + B + 1
  let S : ℝ := A * Real.exp (-c * R ^ 2 / 16)
  have hH : 0 ≤ H := by dsimp only [H]; linarith only [hβ0, hβB]
  have hS : 0 ≤ S := mul_nonneg hA (Real.exp_pos _).le
  have hhalf : ∀ r ∈ Icc (u - u / n) u, u / 2 ≤ r := fun r hr => half_radius_le_of_langer_interval hn hu0.le hr.1
  have hrpos : ∀ r ∈ Icc (u - u / n) u, 0 < r := fun r hr => (half_pos hu0).trans_le (hhalf r hr)
  have hrhalf : ∀ r ∈ Icc (u - u / n) u, (1 : ℝ) / 2 ≤ r := fun r hr => (div_le_div_of_nonneg_right hu.1 (by norm_num)).trans (hhalf r hr)
  have hrfar : ∀ r ∈ Icc (u - u / n) u, L ≤ R - r := fun r hr => by linarith only [hfar, hu.2, hr.2]
  have hvalue : ∀ r ∈ Icc (u - u / n) u, |Real.sqrt r * φ r| ≤ Real.sqrt R * S := fun r hr => (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg r) (hφcap r (hrpos r hr)).1)).trans_le (by simpa only [S, mul_assoc, mul_comm, mul_left_comm] using (hGauss r (hrpos r hr) (hrfar r hr)).trans (mul_le_mul_of_nonneg_left (gaussian_le_on_quarter_core hR0 (hr.2.trans hu.2) hc) (mul_nonneg hA (Real.sqrt_nonneg R))))
  have hgamma : ∀ r ∈ Icc (u - u / n) u, |n / r * a r| ≤ 2 * (n / u) := fun r hr => scaled_gauge_abs_le_of_half_radius hn0 hu0 (hhalf r hr) (hacap r (hrpos r hr)).1 (hacap r (hrpos r hr)).2
  have hcoeff : ∀ r ∈ Icc (u - u / n) u, |(n / r * a r) ^ 2 + β * ((φ r) ^ 2 - 1) - 1 / (4 * r ^ 2)| ≤ H * (n / u) ^ 2 := fun r hr => langer_coefficient_abs_le_of_half_radius (hrhalf r hr) ht hβ0 hβB (hφcap r (hrpos r hr)).1 (hφcap r (hrpos r hr)).2 (by norm_num) (hgamma r hr)
  have hcurve : ∀ r ∈ Icc (u - u / n) u, |deriv (deriv (fun s => Real.sqrt s * φ s)) r| ≤ H * (n / u) ^ 2 * (Real.sqrt R * S) := fun r hr => ((congrArg abs (langer_equation_of_radial_scalar_equation hφ (hrpos r hr) (heq r (hrpos r hr)))).trans (abs_mul _ _)).trans_le (mul_le_mul (hcoeff r hr) (hvalue r hr) (abs_nonneg _) (mul_nonneg hH (sq_nonneg _)))
  have hjet := scalar_jet_of_rescaled_local_langer_bounds hφ hn hR0 hu.1 hun hS hH hvalue hcurve
  convert hjet using 1
  dsimp only [H, S]
  ring

end GiantVortex.RadialCore
end
