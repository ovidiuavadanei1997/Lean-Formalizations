module

public import GiantVortex.RadialBoundedCouplingVolterra
public import GiantVortex.RadialGaussianMomentSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharp magnetic Gaussian estimates from actual radial minimality.
The manuscript's Volterra contraction is first used unweighted. Reapplying
its exact formulas with the moving lower endpoint then retains the Gaussian
tail. Splitting at R/2 uses the already proved whole-core Gaussian barrier. -/

public section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_sharp_scaled_magnetic_bounds_le (b : ℝ) (hb : 0 < b)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∃ c > 0, ∃ C > 0, ∃ N : ℕ, 5 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ B →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        2 * L ≤ R ∧ ∀ η ∈ Icc L (R / 2),
          0 ≤ U.2 (R - η) - (1 - (R - η) ^ 2 / R ^ 2) ∧
          (1 + η) * (R * (U.2 (R - η) - (1 - (R - η) ^ 2 / R ^ 2))) ≤
            C * Real.exp (-c * η ^ 2) ∧
          0 ≤ deriv U.2 (R - η) + 2 * (R - η) / R ^ 2 ∧
          R * (deriv U.2 (R - η) + 2 * (R - η) / R ^ 2) ≤
            C * Real.exp (-c * η ^ 2) := by
  obtain ⟨A, hA, c, hc, LG, hLG, NG, hNG, hgauss⟩ :=
    exists_uniform_weighted_core_gaussian_le b hb B hB
  obtain ⟨LQ, hLQ, Q, hQ, Q', _hQ', NQ, hNQ, hbounded⟩ :=
    exists_uniform_scaled_magnetic_remainder_bounds_le b hb B hB
  obtain ⟨D, hD, hdeepAbs⟩ := exists_scaled_deep_core_gaussian_bound hA hc
  obtain ⟨Kq, hKq, hmomentq⟩ := exists_gaussian_moment_sum_bound 2 1
    (show 0 ≤ 16 * A by positivity) (show 0 ≤ 8 * A * Q by positivity) hD hc
  obtain ⟨Kd, hKd, hmomentd⟩ := exists_gaussian_moment_sum_bound 1 0
    (show 0 ≤ 16 * A by positivity) (show 0 ≤ 8 * A * Q by positivity) hD hc
  let K := max Kq Kd
  have hK : 0 < K := hKq.trans_le (le_max_left _ _)
  obtain ⟨C, hC, hweight⟩ := exists_weighted_gaussian_bound hK (half_pos hc)
  let L := max 1 (max LG LQ)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hLG : LG ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLQ : LQ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨cR, hcR, CR, _hCR, NR, _hNR, hcoarse⟩ := exists_uniform_coarse_radius_bounds_le b hb B hB
  obtain ⟨N1, hN1⟩ := exists_nat_ge (4 * L ^ 2 / cR)
  obtain ⟨NB, hNB⟩ := exists_nat_ge (4 * (B + 1))
  refine ⟨L, hL, (c / 2) / 2, half_pos (half_pos hc), C, hC,
    max NQ (max NG (max NR (max N1 NB))), hNQ.trans (le_max_left _ _), ?_⟩
  intro n hn β hβb hβB U hU hmin R hR hE
  have hnQ : NQ ≤ n := by omega
  have hnG : NG ≤ n := by omega
  have hnR : NR ≤ n := by omega
  have hn1 : N1 ≤ n := by omega
  have hnB : NB ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hβ : 0 < β := hb.trans_le hβb
  have hscale := (hcoarse n hnR β hβb hβB U hU hmin R hR hE).1
  have hlarge : 4 * L ^ 2 / cR ≤ (n : ℝ) := hN1.trans (by exact_mod_cast hn1)
  have hRL : 2 * L ≤ R := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 2 * L) hR.le).mp
    (by have h := (div_le_iff₀ hcR).mp hlarge; nlinarith only [h, hscale])
  have hR2 : 2 ≤ R := by linarith only [hL1, hRL]
  have hlargeB : 4 * (B + 1) ≤ (n : ℝ) := hNB.trans (by exact_mod_cast hnB)
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hdegree : 4 * (B + 1) ≤ (n : ℝ) ^ 2 := by
    nlinarith only [hlargeB, hnreal, sq_nonneg ((n : ℝ) - 1)]
  have hGdeep : ∀ u ∈ Ioc 0 (R / 2),
      u * U.1 u ^ 2 ≤ A * R * Real.exp (-c * (R - u) ^ 2) := by
    intro u hu
    exact hgauss n hnG β hβb hβB U hU hmin R hR hE u hu.1
      (by linarith only [hLG, hRL, hu.2])
  have hdeep := deep_core_source_integral_le hA.le hc.le hR2
    (fun u hu => (RadialMagnetic.magnetic_monotonicity_of_minimum (by omega) hU hmin).2.2.2 u hu.1)
    (fun u hu => (hU.2.2.2.1 u hu.1).1)
    (normalized_inner_bound_of_minimum_le hn2 hβ hβB hdegree hU hmin hR2 hE) hGdeep
    (magnetic_source_intervalIntegrable (by omega) hU (half_pos hR))
  have hQactual := (hbounded n hnQ β hβb hβB U hU hmin R hR hE).2
  refine ⟨hRL, ?_⟩
  intro η hη
  have hη1 : 1 ≤ η := hL1.trans hη.1
  have hη0 : 0 < η := zero_lt_one.trans_le hη1
  have hu : R / 2 ≤ R - η := by linarith only [hη.2]
  have hu0 : 0 < R - η := (half_pos hR).trans_le hu
  have huLQ : R - η ≤ R - LQ := by linarith only [hLQ, hη.1]
  have ha : ∀ s > 0, 0 ≤ U.2 s := fun s hs => (hU.2.2.2.1 s hs).2
  have hi := magnetic_source_intervalIntegrable (by omega : 1 ≤ n) hU hu0
  have hDactual := hdeepAbs R hR2 η hη0.le hη.2 _ hdeep
  have hq : ∀ s ∈ Icc (R / 2) (R - η), R * (U.2 s - (1 - s ^ 2 / R ^ 2)) ≤ Q := by
    intro s hs
    exact (hQactual s ⟨hs.1, hs.2.trans huLQ⟩).2.1
  have hG : ∀ s ∈ Icc (R / 2) (R - η),
      s * U.1 s ^ 2 ≤ A * R * Real.exp (-c * (R - s) ^ 2) := by
    intro s hs
    exact hgauss n hnG β hβb hβB U hU hmin R hR hE s ((half_pos hR).trans_le hs.1)
      (by linarith only [hLG, hη.1, hs.2])
  have hv := scaled_volterra_le_of_remainder_bound hR hη0 hA.le hc hQ.le hu
    (le_refl (R - η)) ha hi hDactual hq hG
  rw [← magnetic_remainder_volterra_of_minimum hn2 hβ hU hmin hR hE hu0] at hv
  have hmQ := hmomentq η hη1
  simp only [pow_one] at hmQ
  have hqGauss := (hv.trans hmQ).trans
    (mul_le_mul_of_nonneg_right (le_max_left Kq Kd) (Real.exp_pos _).le)
  have hdv := scaled_derivative_volterra_le_of_remainder_bound hR2 hη0 hA.le hc hQ.le hu
    (le_refl (R - η)) ha hi hDactual hq hG
  rw [← magnetic_remainder_derivative_volterra_of_minimum hn2 hβ hU hmin hR hE hu0] at hdv
  have hmD := hmomentd η hη1
  simp only [pow_one, pow_zero, one_mul] at hmD
  have hdGauss := (hdv.trans hmD).trans
    (mul_le_mul_of_nonneg_right (le_max_right Kq Kd) (Real.exp_pos _).le)
  have hsigns := hQactual (R - η) ⟨hu, huLQ⟩
  have hd0 := mul_nonneg hR.le hsigns.2.2.1
  have hdWeight := hweight η hη0.le _ hdGauss
  refine ⟨hsigns.1, hweight η hη0.le _ hqGauss, hsigns.2.2.1, ?_⟩
  exact (le_mul_of_one_le_left hd0 (by linarith only [hη0])).trans hdWeight

end GiantVortex.RadialCore
end
