module

public import GiantVortex.RadialWeberSmallVolterraData
public import GiantVortex.FiniteWeberNormalizedFactor
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum

/-! Actual radial minimizers and intrinsic terminal frames supply all finite
Volterra data eventually, on each fixed truncation window. The normalized
factor is the literal ratio d/D, with no choice at exceptional indices. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem exists_cutoff_frame_volterra_data (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJord : OrdConnected J) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
    ∀ βs : ℕ → Ioo (0 : ℝ) 4, (∀ j, βs j ∈ J) →
    ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j), Tendsto n atTop atTop →
    ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ),
    ∀ hU : (∀ j, RadialAdmissible (n j) (βs j) (U j)),
    ∀ hmin : (∀ j V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V),
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let T : ℕ → ℝ := fun j => R j ^ (α : ℝ)
    let Φ : ℕ → ℝ → ℝ := fun j η => (U j).1 (R j - η)
    let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
    let p : ℕ → ℝ → ℝ := fun j η =>
      Real.sqrt (Γ j η ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
    let E : ℕ → ℝ → ℝ := fun j η => (βs j : ℝ) * Φ j η ^ 2 -
      (3 / 4 : ℝ) * (derivWithin (p j) (Icc L (T j)) η) ^ 2 / (p j η) ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin (p j) (Icc L (T j))) (Icc L (T j)) η / p j η
    ∀ d g : ℕ → ℝ → ℝ,
    (∀ j, ContDiffOn ℝ 2 (d j) (Icc L (T j)) ∧ ContDiffOn ℝ 2 (g j) (Icc L (T j))) →
    (∀ j η, η ∈ Icc L (T j) →
      derivWithin (derivWithin (d j) (Icc L (T j))) (Icc L (T j)) η =
          (p j η ^ 2 + (βs j : ℝ) * Φ j η ^ 2) * d j η ∧
      derivWithin (derivWithin (g j) (Icc L (T j))) (Icc L (T j)) η =
          (p j η ^ 2 + (βs j : ℝ) * Φ j η ^ 2) * g j η) →
    (∀ j, d j (T j) = FiniteWeber.model (p j) L (-1) 1 (T j) ∧
      derivWithin (d j) (Icc L (T j)) (T j) =
        derivWithin (FiniteWeber.model (p j) L (-1) 1) (Icc L (T j)) (T j) ∧
      d j L * derivWithin (g j) (Icc L (T j)) L - derivWithin (d j) (Icc L (T j)) L * g j L = 1) →
    let f := fun j η => d j η / FiniteWeber.model (p j) L (-1) 1 η
    ∀ M, L ≤ M → ∀ᶠ j in atTop,
      M ≤ T j ∧ ContinuousOn (p j) (Icc L (T j)) ∧ ContinuousOn (E j) (Icc L (T j)) ∧
      ContinuousOn (f j) (Icc L (T j)) ∧ (∀ s ∈ Icc L (T j), 0 < p j s) ∧
      (∀ s ∈ Icc L (T j), |f j s| ≤ 2) ∧
      (∀ x ∈ Icc L (T j), f j x = 1 + FiniteWeberVolterra.terminalValue (p j) (E j) (f j) L (T j) x) ∧
      (∫ s in L..T j, |E j s| / p j s) ≤ 1 ∧
      (∫ s in M..T j, |E j s| / p j s) ≤ C / M ^ 2 := by
  obtain ⟨L₀, hL₀, C, hC, hdata⟩ := exists_uniform_small_volterra_data J hJ hJord
  refine ⟨L₀, hL₀, C, hC, ?_⟩
  intro α L hL βs hβJ n hn hninf U hU hmin
  dsimp only
  intro d g hC2 hODE hterminal M hLM
  obtain ⟨N, _hN, hactual⟩ := hdata α L hL M hLM
  filter_upwards [hninf.eventually (eventually_ge_atTop N)] with j hj
  obtain ⟨hMT, _hTR, hp, hΦ, hpos, hE, _hfirst, hmass, htail⟩ :=
    hactual (βs j) (hβJ j) (n j) hj (U j) (hU j) (hmin j)
  have hf := FiniteWeberVolterra.normalized_factor_properties _
    (fun η => (βs j : ℝ) * (U j).1
      (radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j) - η) ^ 2)
    (d j) (g j) (hLM.trans_lt hMT) hp hpos
    (continuousOn_const.mul (hΦ.continuousOn.pow 2)) (hC2 j).1 (hC2 j).2
    (fun η hη => (hODE j η hη).1) (fun η hη => (hODE j η hη).2)
    (hterminal j).2.2 (hterminal j).1 (hterminal j).2.1 hmass
  exact ⟨hMT.le, hp.continuousOn, hE, hf.1.continuousOn, hpos,
    hf.2.2.2.2, hf.2.2.1, hmass.trans (by norm_num), htail⟩

end GiantVortex.RadialFiniteWeber
end
