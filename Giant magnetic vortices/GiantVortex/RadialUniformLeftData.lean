module

public import GiantVortex.RadialUniformVolterra
public import GiantVortex.RadialRadiusThreshold
public import GiantVortex.RadialMagneticCauchyBounds
public import GiantVortex.RadialTranslationDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform fixed-left magnetic Cauchy data derived from the actual Volterra bounds. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_magnetic_left_data (b : ℝ) (hb : 0 < b) :
    ∃ L0 > 0, ∀ L : ℝ, L0 ≤ L → ∃ B > 0, ∃ N : ℕ, 5 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ 4 →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        2 * L ≤ R ∧ |(n : ℝ) / (R - L) * U.2 (R - L)| ≤ B ∧
          |deriv (fun y => (n : ℝ) / (R + y) * U.2 (R + y)) (-L)| ≤ B := by
  obtain ⟨LV, hLV, Q, hQ, Q', hQ', NV, hNV, hvolterra⟩ := exists_uniform_scaled_magnetic_remainder_bounds b hb
  obtain ⟨cR, hcR, C, _hC, NR, _hNR, hcoarse⟩ := exists_uniform_coarse_radius_bounds b hb
  refine ⟨max LV 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro L hL0
  have hL1 : 1 ≤ L := (le_max_right LV 1).trans hL0
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hLVL : LV ≤ L := (le_max_left LV 1).trans hL0
  let K : ℝ := 1 / cR
  have hK : 0 < K := one_div_pos.mpr hcR
  let B : ℝ := 2 * K + 2 * K * Q' + 2 * K * (2 * L + Q) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨NT, _hNT, hthreshold⟩ := exists_uniform_radius_ge b hb (2 * L) (by positivity)
  refine ⟨B, hB, max NV (max NR NT), hNV.trans (le_max_left _ _), ?_⟩
  intro n hn β hβb hβ4 U hU hmin R hR hE
  have hnV : NV ≤ n := by omega
  have hnR : NR ≤ n := by omega
  have hnT : NT ≤ n := by omega
  have hRL := hthreshold n hnT β hβb hβ4 U hU hmin R hR hE
  have hu1 : 1 ≤ R - L := by linarith only [hL1, hRL]
  have hu : 0 < R - L := zero_lt_one.trans_le hu1
  have hhalf : R / 2 ≤ R - L := by linarith only [hRL]
  have hq := (hvolterra n hnV β hβb hβ4 U hU hmin R hR hE).2 (R - L)
    ⟨hhalf, sub_le_sub_left hLVL R⟩
  have hscale : (n : ℝ) / R ^ 2 ≤ K := by
    apply (div_le_div_iff₀ (pow_pos hR 2) hcR).mpr
    have hs := (hcoarse n hnR β hβb hβ4 U hU hmin R hR hE).1
    nlinarith only [hs]
  have hRa : R * U.2 (R - L) ≤ 2 * L + Q := by
    convert magnetic_value_le_of_scaled_remainder hR hq.2.1 using 1; ring
  have hdata := magnetic_cauchy_le hR hu1 hhalf (Nat.cast_nonneg n) hK.le
    (by positivity : 0 ≤ 2 * L + Q) hQ'.le (hU.2.2.2.1 (R - L) hu).2
    hscale hRa hq.2.2.1 hq.2.2.2
  have haC := (RadialVariation.magnetic_regularity_of_minimum (by omega : 1 ≤ n) hU hmin).1
  have hd := RadialTranslationCalculus.deriv_weighted_translate haC
    (R := R) (y := -L) (n := (n : ℝ)) (by linarith only [hu])
  have hKQ' : 0 ≤ 2 * K * Q' := by positivity
  exact ⟨hRL, (by dsimp [B]; linarith only [hdata.1, hK, hKQ']),
    (by
      rw [hd]
      simpa only [← sub_eq_add_neg] using
        hdata.2.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)))⟩

end GiantVortex.RadialCore
end
