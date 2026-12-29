module

import GiantVortex.EmptyCoreUniformParameters
import GiantVortex.EmptyCoreFrobenius
import GiantVortex.ReflectedFrobeniusUniqueness
import GiantVortex.ReflectedFrobeniusConstruction
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.Linarith

public section
open Set Filter
open scoped Topology
namespace GiantVortex.Internal
open EmptyCore RadialFrobenius

theorem regular_origin_well_defined_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          ∃ hKR : K < R,
            ∃! D : C(Ico K R, ℝ),
              D ⟨K, le_rfl, hKR⟩ = 1 ∧
              (∃ E : C(Ico K R, ℝ), ∃ F G : ℝ → ℝ,
                (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                (∀ x : Ico K R,
                  HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                  HasDerivWithinAt G
                    ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 -
                      (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x)
                    (Ico K R) (x : ℝ))) ∧
              (∃ c : ℝ, 0 < c ∧
                Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                  (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 c)) := by
  intro J hJ _
  obtain ⟨m, hm, K₀, hK₀, hparams⟩ := exists_uniform_core_parameters J hJ
  refine ⟨K₀, hK₀, ?_⟩
  intro K hK
  obtain ⟨N, hN, hdata⟩ := hparams K hK
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  obtain ⟨hKR, hK1, hmK, hslope⟩ := hdata β hβ n hn U hU hmin
  have hR : R ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hK1 |>.trans hKR)
  let a := -((n : ℝ) ^ 2 / (2 * R ^ 2)) - (β : ℝ) / 4
  let b := (n : ℝ) ^ 2 / (4 * R ^ 4)
  have hB : 0 < branch n a b (R - K) :=
    (branch_empty_core_positive n β.property.2.le hm hK1 hmK hKR hslope
      (R - K) ⟨sub_pos.mpr hKR, le_rfl⟩).1
  refine ⟨hKR, normalizedValueMap n a b K R, ?_, ?_⟩
  · refine ⟨normalized_value_at_left n a b hKR hB.ne', ?_,
      1 / branch n a b (R - K), one_div_pos.mpr hB,
      normalized_value_origin_limit n a b K R⟩
    refine ⟨normalizedJetMap n a b K R,
      (fun t => branch n a b (R - t) / branch n a b (R - K)),
      (fun t => -deriv (branch n a b) (R - t) / branch n a b (R - K)),
      (fun _ => ⟨rfl, rfl⟩), ?_⟩
    intro x
    have hj := normalized_maps_jets n a b K R x
    refine ⟨hj.1, hj.2.congr_deriv ?_⟩
    exact congrArg (fun v => v * normalizedValueMap n a b K R x)
      (potential_specialization n R β (R - x) hR (sub_pos.mpr x.property.2).ne')
  · intro D hD
    rcases hD with ⟨hDnorm, ⟨E, F, G, hrep, hjets⟩, c, _hc, hlim⟩
    have hgeneric : ∀ x : Ico K R,
        HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
        HasDerivWithinAt G
          ((((n : ℝ) ^ 2 - 1 / 4) / (R - x) ^ 2 + 4 * a + 4 * b * (R - x) ^ 2) * D x)
          (Ico K R) (x : ℝ) := by
      intro x
      refine ⟨(hjets x).1, (hjets x).2.congr_deriv ?_⟩
      exact congrArg (fun v => v * D x)
        (potential_specialization n R β (R - x) hR (sub_pos.mpr x.property.2).ne').symm
    apply ContinuousMap.ext
    intro x
    exact reflected_competitor_eq n (le_trans (by decide : 1 ≤ 2) (hN.trans hn))
      a b hKR D E F G hrep hgeneric hlim hDnorm x

end GiantVortex.Internal
end
