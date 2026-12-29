module

public import GiantVortex.RadialDeepCoreScalarEquation
public import GiantVortex.RadialDeepCorePolynomialWeights
public import GiantVortex.RadialBoundedCouplingGaussian
public import GiantVortex.RadialMinimizerInnerDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual scalar deep-core estimate with explicit coarse-radius coefficients. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem deep_core_scalar_jet_of_minimum_le
    {n : ℕ} {β R B C_R K_R : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 2 ≤ n) (hβ : 0 < β) (hβB : β ≤ B)
    (hC : 0 < C_R) (hK : 0 < K_R)
    (hscaleUpper : R ^ 2 ≤ C_R * (n : ℝ))
    (hscaleLower : (n : ℝ) ≤ K_R * R ^ 2)
    (hnScale : C_R ≤ (n : ℝ))
    (hlarge : 4 * (B + 1) ≤ (n : ℝ) ^ 2)
    (hfar : 4 * max 1 (C_R * (B + 4)) ≤ R)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0]
      (fun r : ℝ => r ^ 4)) :
    let κ := 1 / (4 * C_R)
    let A := Real.exp (κ * (C_R * (B + 4)) ^ 2)
    ∀ u ∈ Ioc (0 : ℝ) (3 * R / 4),
      U.1 u + |deriv U.1 u| ≤
        (A * ((18 + 2 * B) * K_R + 1 + K_R ^ 2 + B)) *
          R ^ 5 * Real.exp (-κ * R ^ 2 / 16) := by
  let κ : ℝ := 1 / (4 * C_R)
  let A : ℝ := Real.exp (κ * (C_R * (B + 4)) ^ 2)
  change ∀ u ∈ Ioc (0 : ℝ) (3 * R / 4), U.1 u + |deriv U.1 u| ≤ (A * ((18 + 2 * B) * K_R + 1 + K_R ^ 2 + B)) * R ^ 5 * Real.exp (-κ * R ^ 2 / 16)
  have hB : 0 ≤ B := hβ.le.trans hβB
  have hR4 : 4 ≤ R := by linarith only [hfar, le_max_left (1 : ℝ) (C_R * (B + 4))]
  have hR1 : 1 ≤ R := by linarith only [hR4]
  have hR2 : 2 ≤ R := by linarith only [hR4]
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hRn : R ≤ (n : ℝ) := (sq_le_sq₀ hR0 hn0).mp (hscaleUpper.trans (by nlinarith only [mul_le_mul_of_nonneg_right hnScale hn0]))
  have hκ : 0 < κ := one_div_pos.mpr (mul_pos (by norm_num) hC)
  have hA : 0 < A := Real.exp_pos _
  have hCm : 0 ≤ 18 + 2 * B := by linarith only [hB]
  have hpow := scalar_polynomial_weights_le hR1 hn0 hK.le hB hscaleLower
  have hmidC : (18 + 2 * B) * K_R ≤ (18 + 2 * B) * K_R + 1 + K_R ^ 2 + B := by nlinarith only [sq_nonneg K_R, hB]
  have hinnerC : 1 + K_R ^ 2 + B ≤ (18 + 2 * B) * K_R + 1 + K_R ^ 2 + B := by nlinarith only [mul_nonneg hCm hK.le]
  have hgauss := langer_gaussian_of_minimum_le hn hβ hβB hU hmin hC hR2 hscaleUpper hE
  obtain ⟨hφ, _, hEq⟩ := RadialVariation.classical_equations_of_minimum (by omega) hU hmin
  have hacap := (RadialMagnetic.magnetic_monotonicity_of_minimum (by omega) hU hmin).2.2.2
  have hφcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  have hG : ∀ r : ℝ, 0 < r → max 1 (C_R * (B + 4)) ≤ R - r → Real.sqrt r * U.1 r ≤ A * Real.sqrt R * Real.exp (-κ * (R - r) ^ 2) := fun r hr hcut => by simpa only [κ, A, mul_comm, mul_left_comm, mul_assoc] using hgauss r hr ((le_max_right 1 _).trans hcut)
  intro u hu
  by_cases hu1 : u ≤ 1
  have hlinear := normalized_inner_bound_of_minimum_le hn hβ hβB hlarge hU hmin hR2 hE u ⟨hu.1, hu1⟩
  have hinner := inner_deriv_bound_of_minimum_le hn hβ hβB hlarge hU hmin hR2 hE u ⟨hu.1, hu1⟩
  have hφone : 0 ≤ U.1 1 := (hU.2.2.2.1 1 (by norm_num)).1
  have hvalue : U.1 u ≤ U.1 1 := hlinear.trans (mul_le_of_le_one_right hφone hu1)
  have hfar1 : C_R * (B + 4) ≤ R - 1 := by linarith only [hfar, le_max_left (1 : ℝ) (C_R * (B + 4)), le_max_right (1 : ℝ) (C_R * (B + 4))]
  have hφoneG : U.1 1 ≤ A * Real.sqrt R * Real.exp (-κ * (R - 1) ^ 2) := by simpa only [Real.sqrt_one, one_mul, κ, A, mul_comm, mul_left_comm, mul_assoc] using hgauss 1 (by norm_num) hfar1
  have hφoneGG := hφoneG.trans (mul_le_mul_of_nonneg_left (gaussian_le_on_quarter_core hR0 (show (1 : ℝ) ≤ 3 * R / 4 by linarith only [hR4]) hκ.le) (mul_nonneg hA.le (Real.sqrt_nonneg R)))
  have hfactor : 0 ≤ 1 + (n : ℝ) ^ 2 + B := add_nonneg (add_nonneg zero_le_one (sq_nonneg (n : ℝ))) hB
  have hjet : U.1 u + |deriv U.1 u| ≤ (1 + (n : ℝ) ^ 2 + B) * U.1 1 := by nlinarith only [hvalue, hinner]
  have hscaledG := mul_le_mul_of_nonneg_left hφoneGG hfactor
  have hscaledP := mul_le_mul_of_nonneg_left hpow.2 (mul_nonneg hA.le (Real.exp_pos (-κ * R ^ 2 / 16)).le)
  have hscaledC := mul_le_mul_of_nonneg_left hinnerC (mul_nonneg (mul_nonneg hA.le (pow_nonneg hR0 5)) (Real.exp_pos (-κ * R ^ 2 / 16)).le)
  nlinarith only [hjet, hscaledG, hscaledP, hscaledC]
  have huone : 1 ≤ u := (lt_of_not_ge hu1).le
  have hjet := deep_core_scalar_jet_of_radial_equation hφ hn2 hR4 hRn (le_max_left 1 (C_R * (B + 4))) hfar hA.le hκ.le hβ.le hβB (fun r hr => ⟨(hU.2.2.2.1 r hr).1, hφcap r hr⟩) (fun r hr => ⟨(hU.2.2.2.1 r hr).2, hacap r hr⟩) (fun r hr => (hEq r hr).1) hG ⟨huone, hu.2⟩
  rw [abs_of_nonneg (hU.2.2.2.1 u hu.1).1] at hjet
  have hscaledP := mul_le_mul_of_nonneg_left hpow.1 (mul_nonneg (mul_nonneg hA.le hCm) (Real.exp_pos (-κ * R ^ 2 / 16)).le)
  have hscaledC := mul_le_mul_of_nonneg_left hmidC (mul_nonneg (mul_nonneg hA.le (pow_nonneg hR0 5)) (Real.exp_pos (-κ * R ^ 2 / 16)).le)
  nlinarith only [hjet, hscaledP, hscaledC]

end GiantVortex.RadialCore
end
