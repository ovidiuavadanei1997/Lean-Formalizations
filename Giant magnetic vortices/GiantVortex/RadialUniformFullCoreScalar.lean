module

public import GiantVortex.RadialCoreGaussianAbsorption
public import GiantVortex.RadialDeepCoreScalarPolynomial
public import GiantVortex.RadialUniformScalarJetBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform full-core scalar estimates on positive physical radii. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_full_core_scalar_bounds_le
    (b : ℝ) (hb : 0 < b) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∃ S : ℝ, 0 < S ∧
      ∃ N : ℕ, 5 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ B →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0]
          (fun r : ℝ => r ^ 4) →
        4 * L ≤ R ∧
          ∀ M ∈ Icc L (R / 4), ∀ u ∈ Ioc (0 : ℝ) (R - M),
            U.1 u + |deriv U.1 u| / (1 + R - u) ≤
              S * Real.exp (-c * M ^ 2) := by
  obtain ⟨cR, hcR, CR, hCR, NR, hNR, hcoarse⟩ := exists_uniform_coarse_radius_bounds_le b hb B hB
  obtain ⟨Lo, hLo, co, hco, So, hSo, No, hNo, houter⟩ := exists_uniform_scalar_jet_bounds_le b hb B hB
  let K : ℝ := cR⁻¹
  let LG : ℝ := CR * (B + 4)
  let L : ℝ := max 1 (max Lo LG)
  let κ : ℝ := 1 / (4 * CR)
  let A : ℝ := Real.exp (κ * LG ^ 2)
  let C₀ : ℝ := A * ((18 + 2 * B) * K + 1 + K ^ 2 + B)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hLoL : Lo ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLGL : LG ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 < K := inv_pos.mpr hcR
  have hκ : 0 < κ := one_div_pos.mpr (mul_pos (by norm_num) hCR)
  have hA : 0 < A := Real.exp_pos _
  have hC₀ : 0 < C₀ := mul_pos hA (by nlinarith only [mul_nonneg (show 0 ≤ 18 + 2 * B by linarith only [hB]) hK.le, sq_nonneg K, hB])
  obtain ⟨D, hD, habsorb⟩ := exists_polynomial_radius_gaussian_bound C₀ κ hC₀ hκ
  let c : ℝ := min co (κ / 32)
  have hc : 0 < c := lt_min hco (div_pos hκ (by norm_num))
  obtain ⟨Nd, hNd⟩ := exists_nat_ge (max CR (4 * (B + 1)))
  obtain ⟨Nt, hNt⟩ := exists_nat_ge ((4 * L) ^ 2 / cR)
  refine ⟨L, hL1, c, hc, So + D, add_pos hSo hD, max (max No NR) (max Nd Nt), by omega, ?_⟩
  intro n hn β hβb hβB U hU hmin R hR hE
  have hno : No ≤ n := by omega
  have hnr : NR ≤ n := by omega
  have hnd : Nd ≤ n := by omega
  have hnt : Nt ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hβ : 0 < β := hb.trans_le hβb
  have hscale := hcoarse n hnr β hβb hβB U hU hmin R hR hE
  have hdegree : max CR (4 * (B + 1)) ≤ (n : ℝ) := hNd.trans (by exact_mod_cast hnd)
  have hnScale : CR ≤ (n : ℝ) := (le_max_left _ _).trans hdegree
  have hnlarge : 4 * (B + 1) ≤ (n : ℝ) := (le_max_right _ _).trans hdegree
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1, sq_nonneg ((n : ℝ) - 1)]
  have hlarge : 4 * (B + 1) ≤ (n : ℝ) ^ 2 := hnlarge.trans hnSq
  have hthreshold : (4 * L) ^ 2 / cR ≤ (n : ℝ) := hNt.trans (by exact_mod_cast hnt)
  have hLfar : 4 * L ≤ R := (sq_le_sq₀ (mul_nonneg (by norm_num) hL0.le) hR.le).mp (by nlinarith only [(div_le_iff₀ hcR).mp hthreshold, hscale.1])
  have hnscale : (n : ℝ) ≤ K * R ^ 2 := ((le_div_iff₀ hcR).mpr (by simpa only [mul_comm] using hscale.1)).trans_eq ((div_eq_mul_inv (R ^ 2) cR).trans (mul_comm _ _))
  have hfar : 4 * max 1 (CR * (B + 4)) ≤ R := (mul_le_mul_of_nonneg_left (max_le hL1 hLGL) (by norm_num : (0 : ℝ) ≤ 4)).trans hLfar
  have hpoly : ∀ u ∈ Ioc (0 : ℝ) (3 * R / 4), U.1 u + |deriv U.1 u| ≤ C₀ * R ^ 5 * Real.exp (-κ * R ^ 2 / 16) := deep_core_scalar_jet_of_minimum_le hn2 hβ hβB hCR hK hscale.2 hnscale hnScale hlarge hfar hU hmin hE
  refine ⟨hLfar, ?_⟩
  intro M hM u hu
  have hM0 : 0 < M := hL0.trans_le hM.1
  have hMR : M ≤ R := by linarith only [hM.2, hR]
  have hden : 1 ≤ 1 + R - u := by linarith only [hu.2, hM.1, hL1]
  by_cases hdeep : u ≤ 3 * R / 4
  have hweight : U.1 u + |deriv U.1 u| / (1 + R - u) ≤ U.1 u + |deriv U.1 u| := by simpa only [add_comm] using add_le_add_left (div_le_self (abs_nonneg (deriv U.1 u)) hden) (U.1 u)
  have hbound := (hweight.trans (hpoly u ⟨hu.1, hdeep⟩)).trans (habsorb R hR.le M hM0.le hMR)
  have hrate := gaussian_le_of_distance_and_rate hc.le (min_le_right co (κ / 32)) hM0.le (le_refl M)
  exact hbound.trans ((mul_le_mul_of_nonneg_left hrate hD.le).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hSo.le) (Real.exp_pos (-c * M ^ 2)).le))
  have hη : R - u ∈ Icc Lo (R / 4) := ⟨by linarith only [hLoL, hM.1, hu.2], by linarith only [lt_of_not_ge hdeep]⟩
  have hpoint := houter n hno β hβb hβB U hU hmin R hR hE (R - u) hη
  rw [deriv_comp_const_sub, abs_neg, sub_sub_cancel, ← add_sub_assoc] at hpoint
  have hrate := gaussian_le_of_distance_and_rate hc.le (min_le_left co (κ / 32)) hM0.le (show M ≤ R - u by linarith only [hu.2])
  exact hpoint.trans ((mul_le_mul_of_nonneg_left hrate hSo.le).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (Real.exp_pos (-c * M ^ 2)).le))

end GiantVortex.RadialCore
end
