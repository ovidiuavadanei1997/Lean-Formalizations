module

public import GiantVortex.InterfaceWKBNormalizedError
public import GiantVortex.InterfaceWKBEndpointPrefactor
public import GiantVortex.RelativeProductError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform endpoint normalization of every actual limiting recessive solution. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_endpoint_normalization_error
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ β ∈ J, ∀ L : ℝ, L₀ ≤ L →
      let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
      let D := FiniteWeber.model p L (-1) 1
      ∀ d : ℝ → ℝ, ContDiffOn ℝ 2 d (Ici L) →
        (∀ η ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) η =
          ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ) +
            (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * d η) →
        Tendsto (fun η => d η / D η) atTop (𝓝 1) →
        |d L * sqrt (sqrt (β : ℝ) * L) - 1| ≤ C / L ^ 2 := by
  obtain ⟨C₁, hC₁, L₁, hL₁, hwkb⟩ := exists_uniform_normalized_solution_error J hJ
  obtain ⟨C₂, hC₂, hpref⟩ := exists_uniform_endpoint_prefactor_error J hJ
  obtain ⟨L₀, _hL₀pos, hL₀, hsmall⟩ := FiniteWeber.exists_common_smallness_cutoff L₁ C₂ hC₂.le
  refine ⟨2 * C₁ + C₂, by positivity, L₀, hL₁.trans hL₀, ?_⟩
  intro β hβ L hL p D d hd hode hnorm
  have hLtwo : 2 ≤ L := (hL₁.trans hL₀).trans hL
  have he₁ := hwkb β hβ L (hL₀.trans hL) d hd hode hnorm L le_rfl
  have he₂ := hpref β hβ L hLtwo
  have hv : |sqrt (sqrt (β : ℝ) * L / p L)| ≤ 2 := by
    nlinarith only [he₂, (hsmall L hL).2, le_abs_self (sqrt (sqrt (β : ℝ) * L / p L) - 1),
      abs_of_nonneg (sqrt_nonneg (sqrt (β : ℝ) * L / p L))]
  have hp0 : 0 < p L := ((limiting_momentum_properties β hLtwo).2 L le_rfl).1
  have heq : d L * sqrt (sqrt (β : ℝ) * L) = (d L / D L) * sqrt (sqrt (β : ℝ) * L / p L) := by
    rw [show D L = (sqrt (p L))⁻¹ from FiniteWeber.model_at_base p L,
      sqrt_div (mul_nonneg (sqrt_nonneg _) (zero_le_two.trans hLtwo))]
    field_simp [(sqrt_pos.mpr hp0).ne']
  exact (congrArg (fun x : ℝ => |x - 1|) heq).trans_le
    ((RelativeError.product_error_le hv he₁ he₂).trans_eq (by ring))

end GiantVortex.InterfaceWKB
end
