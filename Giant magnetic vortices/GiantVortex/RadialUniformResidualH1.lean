module

public import GiantVortex.RadialUniformLocalC2
public import GiantVortex.ScalarGeometricResidualH1
import Mathlib.Tactic.Linarith

/-! The uniform H¹ geometric residual bound, produced from full radial minimality. -/

public section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_uniform_actual_residual_h1 (b : ℝ) (hb : 0 < b) (L : ℝ) (hL : 0 < L) :
    ∃ C > 0, ∃ N : ℕ, 5 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ 4 →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        let φ := fun y => U.1 (R + y)
        let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
        2 ≤ R ∧ 2 * L ≤ R ∧ ∃ r : IntervalH1 E (-L) L,
          IntervalH1Analysis.component 0 r =ᵐ[volume.restrict (Icc (-L) L)]
            (fun y => WithLp.toLp 2 ![-(R + y)⁻¹ * deriv φ y,
              -(R + y)⁻¹ * deriv Γ y + ((R + y)⁻¹) ^ 2 * Γ y]) ∧
          IntervalH1Analysis.component 1 r =ᵐ[volume.restrict (Icc (-L) L)]
            (fun y => WithLp.toLp 2 ![((R + y)⁻¹) ^ 2 * deriv φ y - (R + y)⁻¹ * deriv (deriv φ) y,
              -(R + y)⁻¹ * deriv (deriv Γ) y + 2 * ((R + y)⁻¹) ^ 2 * deriv Γ y -
                2 * ((R + y)⁻¹) ^ 3 * Γ y]) ∧
          ‖r‖ ≤ C / R := by
  obtain ⟨D, hD, N, hN, hjet⟩ := exists_uniform_translated_c2_bounds b hb L hL.le
  refine ⟨40 * Real.sqrt (2 * L) * D,
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))) hD, N, hN, ?_⟩
  intro n hn β hβb hβ4 U hU hmin R hR hE
  obtain ⟨hR2, hRL, _hφc, _hΓc, hbnd⟩ := hjet n hn β hβb hβ4 U hU hmin R hR hE
  have hpos : ∀ y ∈ Icc (-L) L, 0 < R + y := by
    intro y hy
    linarith only [hy.1, hRL, hR2]
  obtain ⟨hφ, ha, _heq⟩ := RadialVariation.classical_equations_of_minimum (by omega : 1 ≤ n) hU hmin
  exact ⟨hR2, hRL, exists_geometric_residual_h1 hL hR2 hRL hD.le
    (fun y hy => RadialTranslationCalculus.contDiffAt_translate hφ (hpos y hy))
    (fun y hy => RadialTranslationCalculus.contDiffAt_weighted_translate ha (hpos y hy)) hbnd⟩

end GiantVortex.RadialCore
end
