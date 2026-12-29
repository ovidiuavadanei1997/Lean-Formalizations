module

public import GiantVortex.PhysicalCoreJetBounds
public import GiantVortex.PhysicalCoreJetConstruction
public import GiantVortex.GaussianIntervalJetDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Small weaker-weight balls for the actual finite physical pair. The norm is
the literal sum of its two interval jet norms. No strong-chart weight is changed
and no physical ball membership is assumed. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_physical_core_jet_bounds
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ K : ℝ, L ≤ K → ∀ cw : ℝ, cw ≤ a → ∀ p : ℝ, 0 ≤ p →
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ : ℝ → ℝ := fun η => U.1 (R - η)
            let H : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η) -
              ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2)
            ∀ T : ℝ, K < T → T ≤ R / 4 →
              ∃ ha : -1 < K, ∃ Z : IntervalC1.Jet K T × IntervalC1.Jet K T,
                (∀ x : Icc K T,
                  IntervalC1.value Z.1 x = Φ x ∧ IntervalC1.velocity Z.1 x = deriv Φ x ∧
                  IntervalC1.value Z.2 x = H x ∧ IntervalC1.velocity Z.2 x = deriv H x) ∧
                IntervalGaussian.jetNorm ha cw p Z.1 + IntervalGaussian.jetNorm ha cw p Z.2 ≤
                  (4 * A * Real.exp (-a * K ^ 2)) * (1 + K) ^ (-p) := by
  obtain ⟨L, hL, a, A, ha, hA, N, hN, hbound⟩ := exists_uniform_physical_core_gaussian J hJ
  refine ⟨L, hL, a, A, ha, hA, N, hN, ?_⟩
  intro K hK cw hcw p hp β hβ n hn U hU hmin R Φ H T hKT hT
  have hTR : T < R := by linarith only [hT, hKT, hK, hL]
  have hK0 : 0 ≤ K := by linarith only [hK, hL]
  have hpos : -1 < K := by linarith only [hK, hL]
  obtain ⟨Z, hZ⟩ := exists_physical_core_jets (K := K) (by omega : 1 ≤ n) hU hmin hTR
  have hg (x : Icc K T) := hbound β hβ n hn U hU hmin x
    ⟨hK.trans x.property.1, x.property.2.trans hT⟩
  refine ⟨hpos, Z, hZ, ?_⟩
  have hφ := IntervalGaussian.jetNorm_le_of_gaussian_envelope hpos hK0 hcw hp hA.le Z.1
    (fun x => by rw [(hZ x).1]; exact (hg x).1)
    (fun x => by rw [(hZ x).2.1]; exact (hg x).2.1)
  have hH := IntervalGaussian.jetNorm_le_of_gaussian_envelope hpos hK0 hcw hp hA.le Z.2
    (fun x => by rw [(hZ x).2.2.1]; exact (hg x).2.2.1)
    (fun x => by
      rw [(hZ x).2.2.2]
      refine (hg x).2.2.2.trans ?_
      nlinarith only [mul_nonneg (hK0.trans x.property.1)
        (mul_nonneg hA.le (Real.exp_pos (-a * (x : ℝ) ^ 2)).le)])
  exact (add_le_add hφ hH).trans_eq (by ring)

theorem exists_uniform_physical_core_small_ball
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε →
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ K : ℝ, K₀ ≤ K → ∀ cw : ℝ, cw ≤ a → ∀ p : ℝ, 0 ≤ p →
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ : ℝ → ℝ := fun η => U.1 (R - η)
            let H : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η) -
              ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2)
            ∀ T : ℝ, K < T → T ≤ R / 4 →
              ∃ ha : -1 < K, ∃ Z : IntervalC1.Jet K T × IntervalC1.Jet K T,
                (∀ x : Icc K T,
                  IntervalC1.value Z.1 x = Φ x ∧ IntervalC1.velocity Z.1 x = deriv Φ x ∧
                  IntervalC1.value Z.2 x = H x ∧ IntervalC1.velocity Z.2 x = deriv H x) ∧
                IntervalGaussian.jetNorm ha cw p Z.1 + IntervalGaussian.jetNorm ha cw p Z.2 ≤
                  ε * (1 + K) ^ (-p) := by
  obtain ⟨L, hL, a, A, ha, hA, N, hN, hbound⟩ := exists_uniform_physical_core_jet_bounds J hJ
  refine ⟨a, ha, fun ε hε => ?_⟩
  have hsq : Tendsto (fun K : ℝ => K ^ 2) atTop atTop :=
    Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
  have he : Tendsto (fun K : ℝ => 4 * A * Real.exp (-a * K ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (hsq.const_mul_atTop_of_neg (neg_neg_of_pos ha))).const_mul (4 * A)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (he.eventually_lt_const hε)
  refine ⟨max L S, hL.trans (le_max_left _ _), N, hN, ?_⟩
  intro K hK cw hcw p hp β hβ n hn U hU hmin R Φ H T hKT hT
  have hLK : L ≤ K := (le_max_left _ _).trans hK
  obtain ⟨hpos, Z, hZ, hnorm⟩ := hbound K hLK cw hcw p hp β hβ n hn U hU hmin T hKT hT
  refine ⟨hpos, Z, hZ, hnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hS K ((le_max_right _ _).trans hK)).le
    (Real.rpow_nonneg (by linarith only [hLK, hL]) _)

end GiantVortex.RadialCore
end
