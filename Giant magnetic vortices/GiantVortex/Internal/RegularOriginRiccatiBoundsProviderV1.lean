module

import GiantVortex.EmptyCoreUniformParameters
import GiantVortex.EmptyCoreNormalizedBounds
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Set Filter
open scoped Topology
namespace GiantVortex.Internal
open EmptyCore RadialFrobenius

/-- Uniform logarithmic-slope and Gaussian-ratio bounds for the normalized regular-origin
empty-core solution. The same interval value and first jet satisfy the complete source
equation and origin normalization; every estimate concerns that same constructed pair. -/
theorem regular_origin_riccati_bounds_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
        ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
          ∃ N : ℕ, ∃ hN : 2 ≤ N,
            ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
            ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
            ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
              let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
              ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ),
                D ⟨K, le_rfl, hKR⟩ = 1 ∧
                (∃ F G : ℝ → ℝ,
                  (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                  (∀ x : Ico K R,
                    HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                    HasDerivWithinAt G
                      ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - (β : ℝ) -
                        1 / (4 * (R - x) ^ 2)) * D x) (Ico K R) (x : ℝ))) ∧
                (∃ a : ℝ, 0 < a ∧
                  Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                    (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                (∀ x : Ico K R,
                  let π := Real.sqrt (((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 -
                    (β : ℝ) - 1 / (4 * (R - x) ^ 2))
                  0 < D x ∧ c * (1 + (x : ℝ)) ≤ -E x / D x ∧
                    |(-E x / D x) - π| ≤ C * π / (1 + (x : ℝ))) ∧
                (∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
                  D y / D x ≤ C * Real.exp (-c * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2))) :=
by
  intro J hJ _
  obtain ⟨m, hm, K₀, hK₀, hparams⟩ := exists_uniform_core_parameters J hJ
  refine ⟨max K₀ 4, lt_of_lt_of_le hK₀ (le_max_left _ _), ?_⟩
  intro K hK
  have hK4 : 4 ≤ K := (le_max_right K₀ 4).trans hK
  obtain ⟨N, hN, hdata⟩ := hparams K ((le_max_left K₀ 4).trans hK)
  refine ⟨m / 8, div_pos hm (by norm_num), max 1 (16 / m),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  obtain ⟨hKR, hK1, hmK, hslope⟩ := hdata β hβ n hn U hU hmin
  have hR : R ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hK1 |>.trans hKR)
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) (hN.trans hn)
  let a := -((n : ℝ) ^ 2 / (2 * R ^ 2)) - (β : ℝ) / 4
  let b := (n : ℝ) ^ 2 / (4 * R ^ 4)
  have hB : 0 < branch n a b (R - K) :=
    (branch_empty_core_positive n β.property.2.le hm hK1 hmK hKR hslope
      (R - K) ⟨sub_pos.mpr hKR, le_rfl⟩).1
  refine ⟨hKR, normalizedValueMap n a b K R, normalizedJetMap n a b K R,
    normalized_value_at_left n a b hKR hB.ne', ?_, ?_, ?_, ?_⟩
  · refine ⟨(fun t => branch n a b (R - t) / branch n a b (R - K)),
      (fun t => -deriv (branch n a b) (R - t) / branch n a b (R - K)),
      (fun _ => ⟨rfl, rfl⟩), ?_⟩
    intro x
    have hj := normalized_maps_jets n a b K R x
    refine ⟨hj.1, hj.2.congr_deriv ?_⟩
    exact congrArg (fun v => v * normalizedValueMap n a b K R x)
      (potential_specialization n R β (R - x) hR (sub_pos.mpr x.property.2).ne')
  · exact ⟨1 / branch n a b (R - K), one_div_pos.mpr hB,
      normalized_value_origin_limit n a b K R⟩
  · intro x
    dsimp only
    rcases normalized_log_bounds n hn1 β.property.2.le hm hK4 hmK hKR hslope x with
      ⟨hpositive, hlower, herror0, herror⟩
    have hx4 : 4 ≤ (x : ℝ) := hK4.trans x.property.1
    have ht : 0 < 1 + (x : ℝ) := by linarith only [hx4]
    have hπ := Real.sqrt_nonneg
      (((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - (β : ℝ) -
        1 / (4 * (R - x) ^ 2))
    refine ⟨hpositive, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right
        (show m / 8 ≤ m / 4 by linarith only [hm]) ht.le).trans hlower
    · rw [abs_of_nonneg herror0]
      apply herror.trans
      calc
        _ = ((16 / m) * Real.sqrt
              (((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - (β : ℝ) -
                1 / (4 * (R - x) ^ 2))) / (1 + (x : ℝ)) ^ 2 := by ring
        _ ≤ ((16 / m) * Real.sqrt
              (((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - (β : ℝ) -
                1 / (4 * (R - x) ^ 2))) / (1 + (x : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) hπ) ht
            (by nlinarith only [hx4])
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 (16 / m)) hπ) ht.le
  · intro x y hxy
    exact (normalized_gaussian_ratio n hn1 β.property.2.le hm hK4 hmK hKR hslope x y hxy).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left 1 (16 / m)))

end GiantVortex.Internal
end
