module

public import GiantVortex.FiniteWeberVolterraFixedPoints
public import GiantVortex.FiniteWeberVolterraRegularity
public import GiantVortex.FiniteWeberVolterraSlopeDerivatives
public import GiantVortex.FiniteWeberVolterraSlopeBounds
public import GiantVortex.FiniteWeberVolterraModelIdentities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

public section

open Set MeasureTheory Real
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberModelKernel

namespace GiantVortex.FiniteWeberVolterra

theorem exists_terminal_correction {a b δ : ℝ} {p E : ℝ → ℝ}
    (hab : a < b) (hp : ContDiffOn ℝ 1 p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ x ∈ Icc a b, 0 < p x) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hmass : (∫ s in a..b, |E s| / p s) ≤ δ) :
    ∃ ω : ℝ → ℝ, ContDiffOn ℝ 2 ω (Icc a b) ∧
      (∀ x ∈ Icc a b, ω x = ∫ s in x..b,
        (∫ t in x..s, model p a (-1) 1 s ^ 2 / model p a (-1) 1 t ^ 2) * E s * (1 + ω s)) ∧
      (∀ x ∈ Icc a b, |ω x| ≤ δ) ∧
      (∀ x ∈ Icc a b, |derivWithin ω (Icc a b) x| / p x ≤ 2 * δ) ∧
      ω b = 0 ∧ derivWithin ω (Icc a b) b = 0 ∧
      (∀ x ∈ Icc a b, derivWithin (derivWithin ω (Icc a b)) (Icc a b) x =
        E x * (1 + ω x) + (2 * p x + derivWithin p (Icc a b) x / p x) *
          derivWithin ω (Icc a b) x) := by
  obtain ⟨ω, hω, hfix, hbound⟩ := exists_terminal_fixedPoint hab.le hp.continuousOn hE hp0
    (hδ.trans (by norm_num)) hmass
  have hF : ContinuousOn (fun x => 1 + ω x) (Icc a b) := continuousOn_const.add hω
  have hD : ∀ x ∈ Icc a b, derivWithin ω (Icc a b) x =
      terminalSlope p E (fun s => 1 + ω s) a b x :=
    fun x hx => ((hasDerivWithinAt_terminalValue hp.continuousOn hE hF hp0 hx).congr_of_mem
      hfix hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  have hC2 : ContDiffOn ℝ 2 ω (Icc a b) :=
    (contDiffOn_terminalValue hab hp hE hF hp0).congr hfix
  have hinput : ∀ s ∈ Icc a b, |1 + ω s| ≤ 1 + δ := fun s hs =>
    (abs_add_le 1 (ω s)).trans ((add_le_add (le_refl |(1 : ℝ)|) (hbound s hs)).trans_eq
      (congrArg (fun z : ℝ => z + δ) abs_one))
  have hsmall : 1 + δ ≤ 2 := by linarith
  refine ⟨ω, hC2, (fun x hx => (hfix x hx).trans
    (terminalValue_eq_model_integral hp.continuousOn hE hF hp0 hx)),
    hbound, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  intro x hx
  have hs := hasDerivWithinAt_terminalSlope hp.continuousOn hE hF hp0 hx
    (hp.differentiableOn_one x hx).hasDerivWithinAt
  have hs' := hs.congr_of_mem hD hx
  rw [hD x hx]
  exact hs'.derivWithin (uniqueDiffOn_Icc hab x hx)
  intro x hx
  rw [hD x hx]
  have hb := abs_terminalSlope_div_le hp.continuousOn hE hp0
    (add_nonneg zero_le_one hδ0) hinput hmass hx
  exact hb.trans ((mul_le_mul_of_nonneg_left hsmall hδ0).trans_eq (mul_comm δ 2))
  rw [hfix b ⟨hab.le, le_rfl⟩, terminalValue_endpoint]
  rw [hD b ⟨hab.le, le_rfl⟩, terminalSlope_endpoint]

theorem exists_initial_correction {a b δ : ℝ} {p E : ℝ → ℝ}
    (hab : a < b) (hp : ContDiffOn ℝ 1 p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ x ∈ Icc a b, 0 < p x) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hmass : (∫ s in a..b, |E s| / p s) ≤ δ) :
    ∃ ω : ℝ → ℝ, ContDiffOn ℝ 2 ω (Icc a b) ∧
      (∀ x ∈ Icc a b, ω x = ∫ s in a..x,
        (∫ t in s..x, model p a 1 (1 / 2) s ^ 2 / model p a 1 (1 / 2) t ^ 2) * E s * (1 + ω s)) ∧
      (∀ x ∈ Icc a b, |ω x| ≤ δ) ∧
      (∀ x ∈ Icc a b, |derivWithin ω (Icc a b) x| / p x ≤ 2 * δ) ∧
      ω a = 0 ∧ derivWithin ω (Icc a b) a = 0 ∧
      (∀ x ∈ Icc a b, derivWithin (derivWithin ω (Icc a b)) (Icc a b) x =
        E x * (1 + ω x) + (-2 * p x + derivWithin p (Icc a b) x / p x) *
          derivWithin ω (Icc a b) x) := by
  obtain ⟨ω, hω, hfix, hbound⟩ := exists_initial_fixedPoint hab.le hp.continuousOn hE hp0
    (hδ.trans (by norm_num)) hmass
  have hF : ContinuousOn (fun x => 1 + ω x) (Icc a b) := continuousOn_const.add hω
  have hD : ∀ x ∈ Icc a b, derivWithin ω (Icc a b) x =
      initialSlope p E (fun s => 1 + ω s) a x :=
    fun x hx => ((hasDerivWithinAt_initialValue hp.continuousOn hE hF hp0 hx).congr_of_mem
      hfix hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  have hC2 : ContDiffOn ℝ 2 ω (Icc a b) :=
    (contDiffOn_initialValue hab hp hE hF hp0).congr hfix
  have hinput : ∀ s ∈ Icc a b, |1 + ω s| ≤ 1 + δ := fun s hs =>
    (abs_add_le 1 (ω s)).trans ((add_le_add (le_refl |(1 : ℝ)|) (hbound s hs)).trans_eq
      (congrArg (fun z : ℝ => z + δ) abs_one))
  have hsmall : 1 + δ ≤ 2 := by linarith
  refine ⟨ω, hC2, (fun x hx => (hfix x hx).trans
    (initialValue_eq_model_integral hp.continuousOn hE hF hp0 hx)),
    hbound, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  intro x hx
  have hs := hasDerivWithinAt_initialSlope hp.continuousOn hE hF hp0 hx
    (hp.differentiableOn_one x hx).hasDerivWithinAt
  have hs' := hs.congr_of_mem hD hx
  rw [hD x hx]
  exact hs'.derivWithin (uniqueDiffOn_Icc hab x hx)
  intro x hx
  rw [hD x hx]
  have hb := abs_initialSlope_div_le hp.continuousOn hE hp0
    (add_nonneg zero_le_one hδ0) hinput hmass hx
  exact hb.trans ((mul_le_mul_of_nonneg_left hsmall hδ0).trans_eq (mul_comm δ 2))
  rw [hfix a ⟨le_rfl, hab.le⟩, initialValue_endpoint]
  rw [hD a ⟨le_rfl, hab.le⟩, initialSlope_endpoint]

end GiantVortex.FiniteWeberVolterra

end
