module

public import GiantVortex.RadialBoundedCouplingDeepCore
public import GiantVortex.RadialVolterraEstimate
public import GiantVortex.RadialExactVolterra
public import GiantVortex.CompactVolterraAbsorption
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform magnetic remainder and derivative bounds from full radial minimality.
The Gaussian constants are fixed before the later Volterra cutoff is chosen. -/

public section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_scaled_magnetic_remainder_bounds_le (b : ℝ) (hb : 0 < b)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∃ Q > 0, ∃ Q' > 0, ∃ N : ℕ, 5 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ B →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        2 * L ≤ R ∧ ∀ u ∈ Icc (R / 2) (R - L),
          0 ≤ U.2 u - (1 - u ^ 2 / R ^ 2) ∧
          R * (U.2 u - (1 - u ^ 2 / R ^ 2)) ≤ Q ∧
          0 ≤ deriv U.2 u + 2 * u / R ^ 2 ∧
          R * (deriv U.2 u + 2 * u / R ^ 2) ≤ Q' := by
  obtain ⟨A, hA, c, hc, LG, hLG, NG, hNG, hgauss⟩ := exists_uniform_weighted_core_gaussian_le b hb B hB
  obtain ⟨D, hD, ND, hND, hdeep⟩ := exists_uniform_scaled_deep_core_bound_le b hb B hB
  obtain ⟨L, hL, hLbig, hcontract⟩ := exists_volterra_gaussian_cutoff A (max LG 1) hc
  have hL1 : 1 ≤ L := (le_max_right LG 1).trans hLbig
  have hLGL : LG ≤ L := (le_max_left LG 1).trans hLbig
  let Q : ℝ := 2 * (D + 16 * A * (∫ t in Ici L, t ^ 2 * Real.exp (-c * t ^ 2)))
  have hQ : 0 < Q := mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hD
    (mul_nonneg (by positivity) (gaussian_moment_nonneg 2 c hL.le)))
  let Q' : ℝ := D + 16 * A * (∫ t in Ici L, t * Real.exp (-c * t ^ 2)) +
    8 * A * Q * (∫ t in Ici L, Real.exp (-c * t ^ 2))
  have hM1 : 0 ≤ ∫ t in Ici L, t * Real.exp (-c * t ^ 2) := by
    simpa only [pow_one] using gaussian_moment_nonneg 1 c hL.le
  have hM0 : 0 ≤ ∫ t in Ici L, Real.exp (-c * t ^ 2) := by
    simpa only [pow_zero, one_mul] using gaussian_moment_nonneg 0 c hL.le
  have hQ' : 0 < Q' := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg hD (mul_nonneg (by positivity) hM1))
    (mul_nonneg (by positivity) hM0)
  obtain ⟨cR, hcR, C, _hC, NR, _hNR, hcoarse⟩ := exists_uniform_coarse_radius_bounds_le b hb B hB
  obtain ⟨N1, hN1⟩ := exists_nat_ge (4 * L ^ 2 / cR)
  refine ⟨L, hL, Q, hQ, Q', hQ', max ND (max NG (max NR N1)),
    hND.trans (le_max_left _ _), ?_⟩
  intro n hn β hβb hβB U hU hmin R hR hE
  have hnD : ND ≤ n := by omega
  have hnG : NG ≤ n := by omega
  have hnR : NR ≤ n := by omega
  have hn1 : N1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hβ : 0 < β := hb.trans_le hβb
  have hscale := (hcoarse n hnR β hβb hβB U hU hmin R hR hE).1
  have hlarge : 4 * L ^ 2 / cR ≤ (n : ℝ) := hN1.trans (by exact_mod_cast hn1)
  have hRL : 2 * L ≤ R := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 2 * L) hR.le).mp
    (by have h := (div_le_iff₀ hcR).mp hlarge; nlinarith only [h, hscale])
  have hR2 : 2 ≤ R := by linarith only [hL1, hRL]
  have hhalf : 0 < R / 2 := half_pos hR
  have ha : ∀ s > 0, 0 ≤ U.2 s := fun s hs => (hU.2.2.2.1 s hs).2
  have hq0 : ∀ u ∈ Icc (R / 2) (R - L), 0 ≤ U.2 u - (1 - u ^ 2 / R ^ 2) := by
    intro u hu
    exact sub_nonneg.mpr ((le_max_left _ _).trans
      (RadialMagnetic.lower_parabola_of_minimum hn2 hβ hU hmin hR hE u (hhalf.trans_le hu.1)))
  have hcont : ContinuousOn (fun u => R * (U.2 u - (1 - u ^ 2 / R ^ 2)))
      (Icc (R / 2) (R - L)) := continuousOn_const.mul
    ((hU.2.1.mono (fun u hu => hhalf.trans_le hu.1)).sub (by fun_prop))
  have hDactual := hdeep n hnD β hβb hβB U hU hmin R hR hE
  have hG : ∀ u ∈ Icc (R / 2) (R - L),
      u * U.1 u ^ 2 ≤ A * R * Real.exp (-c * (R - u) ^ 2) := by
    intro u hu
    exact hgauss n hnG β hβb hβB U hU hmin R hR hE u (hhalf.trans_le hu.1)
      (by linarith only [hLGL, hu.2])
  have hbound : ∀ u ∈ Icc (R / 2) (R - L), R * (U.2 u - (1 - u ^ 2 / R ^ 2)) ≤ Q := by
    apply bound_of_compact_max_contraction (by linarith only [hRL]) hcont
      (fun u hu => mul_nonneg hR.le (hq0 u hu)) hcontract
    intro M hM hmax u hu
    have hv := scaled_volterra_le_of_remainder_bound hR hL hA.le hc hM hu.1 hu.2 ha
      (magnetic_source_intervalIntegrable (by omega) hU (hhalf.trans_le hu.1)) hDactual
      (fun s hs => hmax s ⟨hs.1, hs.2.trans hu.2⟩)
      (fun s hs => hG s ⟨hs.1, hs.2.trans hu.2⟩)
    rw [← magnetic_remainder_volterra_of_minimum hn2 hβ hU hmin hR hE (hhalf.trans_le hu.1)] at hv
    convert hv using 1; ring
  refine ⟨hRL, ?_⟩
  intro u hu
  have hu0 : 0 < u := hhalf.trans_le hu.1
  have hI0 : 0 ≤ ∫ s in (0 : ℝ)..u, U.2 s * U.1 s ^ 2 / s := by
    rw [intervalIntegral.integral_of_le hu0.le]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun s hs => div_nonneg (mul_nonneg (ha s hs.1) (sq_nonneg _)) hs.1.le))
  have hd := magnetic_remainder_derivative_volterra_of_minimum hn2 hβ hU hmin hR hE hu0
  have hdBound := scaled_derivative_volterra_le_of_remainder_bound hR2 hL hA.le hc hQ.le hu.1 hu.2 ha
    (magnetic_source_intervalIntegrable (by omega) hU hu0) hDactual
    (fun s hs => hbound s ⟨hs.1, hs.2.trans hu.2⟩) (fun s hs => hG s ⟨hs.1, hs.2.trans hu.2⟩)
  exact ⟨hq0 u hu, hbound u hu,
    (by rw [hd]; exact mul_nonneg (by positivity) hI0),
    (by rw [hd]; exact hdBound)⟩

end GiantVortex.RadialCore
end
