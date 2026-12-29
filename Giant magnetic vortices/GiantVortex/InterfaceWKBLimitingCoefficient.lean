module

public import GiantVortex.InterfaceWKBEndpointNormalization
public import GiantVortex.InterfaceWKBPhysicalTailEstimates
public import GiantVortex.LimitingCoefficientIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform quadratic matching error for the limiting projection coefficient and its actual physical tail coefficient. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_limiting_coefficient_error
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ Ctail : J → ℝ, Continuous Ctail ∧
      (∃ c : ℝ, 0 < c ∧ ∀ β, c ≤ Ctail β) ∧
      (∀ β : J, Tendsto (fun η : ℝ => (interfaceOrbit β.1).1 (-η) /
        (η ^ ((sqrt (β.1 : ℝ) - 1) / 2) * exp (-sqrt (β.1 : ℝ) * η ^ 2 / 2))) atTop (𝓝 (Ctail β))) ∧
      ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ β : J,
      let p := fun t => sqrt ((interfaceOrbit β.1).2 (-t) ^ 2 - (β.1 : ℝ))
      let D := FiniteWeber.model p L (-1) 1
      ∀ d : ℝ → ℝ, ContDiffOn ℝ 2 d (Ici L) →
        (∀ η ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) η =
          ((interfaceOrbit β.1).2 (-η) ^ 2 - (β.1 : ℝ) +
            (β.1 : ℝ) * (interfaceOrbit β.1).1 (-η) ^ 2) * d η) →
        Tendsto (fun η => d η / D η) atTop (𝓝 1) →
        |((interfaceOrbit β.1).1 (-L) / d L * (sqrt (sqrt (β.1 : ℝ)))⁻¹ *
          exp (sqrt (β.1 : ℝ) * L ^ 2 / 2) * L ^ (-(β.1 : ℝ) / (2 * sqrt (β.1 : ℝ)))) /
            Ctail β - 1| ≤ C / L ^ 2 := by
  obtain ⟨Ctail, hct, hlo, hlimit, Lt, hLt, Ct, hCt, htail⟩ := exists_uniform_physical_tail_estimates J hJ
  obtain ⟨Cd, hCd, Ld, hLd, hdError⟩ := exists_uniform_endpoint_normalization_error J hJ
  obtain ⟨L₀, _hL₀pos, hL₀, hsmall⟩ := FiniteWeber.exists_common_smallness_cutoff (max Ld Lt) Cd hCd.le
  refine ⟨Ctail, hct, hlo, hlimit, L₀, hLd.trans ((le_max_left _ _).trans hL₀),
    2 * (Ct + Cd), by positivity, ?_⟩
  intro L hL β p D d hd hode hnorm
  have hLdL : Ld ≤ L := (le_max_left _ _).trans (hL₀.trans hL)
  have he := hdError β.1 β.property L hLdL d hd hode hnorm
  have hu : (1 / 2 : ℝ) ≤ d L * sqrt (sqrt (β.1 : ℝ) * L) := by
    linarith only [(abs_le.mp he).1, (hsmall L hL).2]
  have hd0 : d L ≠ 0 := (mul_ne_zero_iff.mp
    (ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hu))).1
  obtain ⟨c, hc, hclo⟩ := hlo
  rw [limiting_coefficient_identity (sqrt_pos.mpr β.1.property.1)
    (zero_lt_two.trans_le (hLd.trans hLdL)) hd0 (hc.trans_le (hclo β)).ne'
    (sq_sqrt β.1.property.1.le).symm]
  exact (RelativeError.quotient_error_le hu
    (htail β L ((le_max_right _ _).trans (hL₀.trans hL))).1 he).trans_eq (by ring)

end GiantVortex.InterfaceWKB
end
