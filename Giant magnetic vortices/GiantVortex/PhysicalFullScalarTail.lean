module

public import GiantVortex.RadialUniformFullCoreScalar
public import GiantVortex.Frozen.RadialMagneticRadiusV1
import GiantVortex.RadialFiniteWeberMovingDataThresholds
import Mathlib.Tactic.Linarith

/-! The full positive-core estimate in the reflected physical coordinate.
No value at the origin and no scalar tail hypothesis are required. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem exists_uniform_physical_full_scalar_tail
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∃ S : ℝ, 0 < S ∧
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let Φ : ℝ → ℝ := fun η => U.1 (R - η)
        ∀ T ∈ Icc L (R / 4), ∀ η ∈ Ico T R,
          |Φ η| + (1 + η)⁻¹ * |deriv Φ η| ≤ S * Real.exp (-c * T ^ 2) := by
  obtain ⟨b, hb, _hb1, hbJ⟩ := RadialFiniteWeber.moving_data_coupling_lower J hJ
  obtain ⟨L, hL, c, hc, S, hS, N, hN, htail⟩ :=
    exists_uniform_full_core_scalar_bounds_le b hb 4 (by norm_num)
  refine ⟨L, hL, c, hc, S, hS, N, by omega, ?_⟩
  intro β hβ n hn U hU hmin R Φ T hT η hη
  have hchar := (radialMagneticRadius_characterization (by omega : 2 ≤ n)
    β.property.1 hU hmin R).2 rfl
  have hu : R - η ∈ Ioc (0 : ℝ) (R - T) :=
    ⟨sub_pos.mpr hη.2, sub_le_sub_left hη.1 R⟩
  have hbnd := (htail n hn β (hbJ β hβ) β.property.2.le U hU hmin R
    hchar.1 hchar.2).2 T hT (R - η) hu
  have hΦ : 0 ≤ U.1 (R - η) := (hU.2.2.2.1 (R - η) hu.1).1
  have hden : 1 + R - (R - η) = 1 + η := by ring
  simpa only [Φ, deriv_comp_const_sub, abs_neg, abs_of_nonneg hΦ, hden,
    div_eq_mul_inv, mul_comm] using hbnd

end GiantVortex.RadialCore
end
