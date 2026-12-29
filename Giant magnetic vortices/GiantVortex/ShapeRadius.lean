module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Real.Sqrt
import GiantVortex.Frozen.MainAsymptoticsV1
import GiantVortex.RadialSlopeFromRadiusError
import GiantVortex.RadialUniformRadiusEventually
import Mathlib.Tactic.Linarith

public section
open Set Filter
namespace GiantVortex.Shape

/-- Apply the radius expansion of Theorem 1.1 at a single coupling before
changing either Weber exponent. -/
theorem radius_and_slope (β : Ioo (0 : ℝ) 4) :
    ∃ a b D : ℝ, 0 < a ∧ 0 < b ∧ 0 < D ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            a * Real.sqrt (n : ℝ) ≤ R ∧ R ≤ b * Real.sqrt (n : ℝ) ∧
              |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| ≤ D / R := by
  obtain ⟨C, hC, M, hM, hmain⟩ :=
    main_asymptotics.1 {β} isCompact_singleton ordConnected_singleton
  let k := Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4)
  have hk : 0 < k := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.rpow_pos_of_pos β.property.1 _)
  let d := surfaceEnergy β / (2 * (β : ℝ))
  have hD : 0 < C + |d| := add_pos_of_pos_of_nonneg hC (abs_nonneg _)
  obtain ⟨N, _, hlarge⟩ := RadialFiniteWeber.canonical_radius_eventually {β} isCompact_singleton
    (eventually_ge_atTop (2 * (C + |d|)))
  refine ⟨k / 2, 2 * k, 6 * (C + |d|), half_pos hk, by positivity, by positivity,
    max M N, hM.trans (le_max_left _ _), ?_⟩
  intro n hn U hU hm R
  let r := k * Real.sqrt (n : ℝ)
  have hn1 : 1 ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n from le_trans (by decide : 1 ≤ 2)
      (hM.trans ((le_max_left _ _).trans hn)))
  have hb : 2 * (C + |d|) ≤ R := hlarge β rfl n ((le_max_right _ _).trans hn) U hU hm
  have he : |R - (r - d)| ≤ C :=
    (hmain β rfl n ((le_max_left _ _).trans hn) U hU hm).1.trans
      (div_le_self hC.le (Real.one_le_sqrt.mpr hn1))
  have herr : |R - r| ≤ C + |d| := by
    exact
      (abs_sub_le R (r - d) r).trans (add_le_add he
        (show |r - d - r| ≤ |d| by rw [sub_right_comm, sub_self, zero_sub, abs_neg]))
  have hR : 0 < R := by linarith only [hb, hD]
  have hr : 0 < r := by linarith only [hb, hD, (abs_le.mp herr).2]
  refine ⟨?_, ?_, RadialLocalization.slope_error_of_radius_error β.property.1 β.property.2.le
    hR hr (RadialLocalization.reference_radius_sq β.property.1 (Nat.cast_nonneg n)) hD.le
    (by linarith only [hb, hD]) herr⟩
  · dsimp only [r] at herr
    linarith only [hb, (abs_le.mp herr).1, hD]
  · dsimp only [r] at herr
    linarith only [hb, (abs_le.mp herr).2]

end GiantVortex.Shape
end
