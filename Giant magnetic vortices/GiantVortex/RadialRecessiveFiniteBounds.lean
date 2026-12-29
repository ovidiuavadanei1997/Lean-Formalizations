module

public import GiantVortex.RadialRecessiveSymbolData
public import GiantVortex.RadialIntrinsicFrame
public import GiantVortex.RadialRecessiveTerminal
public import GiantVortex.FiniteWeberWronskianRepresentation
public import GiantVortex.RecessiveFrameNumeric
public import GiantVortex.RecessiveModelBounds
public import GiantVortex.FiniteWeberUniformBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual uniform finite-overlap estimates before polynomial absorption. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialFiniteWeber

/-- All pointwise inputs to recessive selection, produced for every intrinsic
frame from full radial minimality and the preceding certified estimates. -/
theorem exists_recessive_finite_bounds :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V →
            radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let T := R ^ (α : ℝ)
          let I := Icc L T
          let Φ : ℝ → ℝ := fun η => U.1 (R - η)
          let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
          let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * Φ η
          let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
          let S : ℝ → ℝ := fun η => ∫ s in L..η, p s
          let D : ℝ → ℝ := fun η => (Real.sqrt (p η))⁻¹ * Real.exp (-S η)
          let G : ℝ → ℝ := fun η => (1 / 2 : ℝ) * (Real.sqrt (p η))⁻¹ * Real.exp (S η)
          ∀ d g : ℝ → ℝ, ContDiffOn ℝ 2 d I → ContDiffOn ℝ 2 g I →
          (∀ η ∈ I,
            derivWithin (derivWithin d I) I η = (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * d η ∧
            derivWithin (derivWithin g I) I η = (p η ^ 2 + (β : ℝ) * Φ η ^ 2) * g η) →
          (d T = D T ∧ derivWithin d I T = derivWithin D I T ∧
            derivWithin g I L * G L = g L * derivWithin G I L ∧
            d L * derivWithin g I L - derivWithin d I L * g L = 1) →
          let A := Ψ L * derivWithin g I L - derivWithin Ψ I L * g L
          let B := d L * derivWithin Ψ I L - derivWithin d I L * Ψ L
          L < T ∧ T < R ∧ ContDiffOn ℝ 2 p I ∧
          (∀ η ∈ I, 1 ≤ p η ∧ p η ≤ K * η ∧ 0 < d η ∧ 0 < g η ∧
            Ψ η = A * d η + B * g η ∧
            D η / 2 ≤ d η ∧ d η ≤ 2 * D η ∧ G η / 2 ≤ g η ∧ g η ≤ 2 * G η) ∧
          |B| * g L ≤ 12 * K ^ 3 * R ^ 2 * Real.exp (-S T) * Real.exp (-c * T ^ 2) := by
  intro J hJ hJord
  obtain ⟨Lb, hLb, c, hc, K, hK, hdata⟩ := exists_recessive_symbol_data J hJ hJord
  obtain ⟨Lf, _, Cf, hCf, hframe⟩ := exists_intrinsic_frame_bounds J hJ hJord
  obtain ⟨L₀, _, hLbase, hsmall⟩ := FiniteWeber.exists_common_smallness_cutoff (max Lb Lf) Cf hCf.le
  have hLb₀ : Lb ≤ L₀ := (le_max_left _ _).trans hLbase
  have hLf₀ : Lf ≤ L₀ := (le_max_right _ _).trans hLbase
  refine ⟨L₀, hLb.trans hLb₀, c, hc, K, hK, ?_⟩
  intro α L hL
  obtain ⟨Nb, hNb, hdata⟩ := hdata α L (hLb₀.trans hL)
  obtain ⟨Nf, _, hframe⟩ := hframe α L (hLf₀.trans hL)
  let N := max Nb Nf
  have hN : 2 ≤ N := hNb.trans (le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  let T := R ^ (α : ℝ)
  let I := Icc L T
  let Φ : ℝ → ℝ := fun η => U.1 (R - η)
  let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
  let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * Φ η
  let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
  let S : ℝ → ℝ := fun η => ∫ s in L..η, p s
  let D : ℝ → ℝ := fun η => (Real.sqrt (p η))⁻¹ * Real.exp (-S η)
  let G : ℝ → ℝ := fun η => (1 / 2 : ℝ) * (Real.sqrt (p η))⁻¹ * Real.exp (S η)
  dsimp only
  intro d g hd hg hODE hnorm
  obtain ⟨hLT, hTR, hpc, hΦ, hraw⟩ := hdata β hβ n ((le_max_left _ _).trans hn) U hU hmin
  obtain ⟨_, _, hp, ed, eg, _, _, hf⟩ := hframe β hβ n ((le_max_right _ _).trans hn)
    U hU hmin d g hd hg hODE hnorm
  have hleft : L ∈ I := ⟨le_rfl, hLT.le⟩
  have hright : T ∈ I := ⟨hLT.le, le_rfl⟩
  have hD : ∀ η ∈ I, 0 < D η := by
    intro η hη
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hp η hη))) (Real.exp_pos _)
  have hG : ∀ η ∈ I, 0 < G η := by
    intro η hη
    exact mul_pos (mul_pos (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr (hp η hη)))) (Real.exp_pos _)
  have hmodes : ∀ η ∈ I, D η / 2 ≤ d η ∧ d η ≤ 2 * D η ∧
      G η / 2 ≤ g η ∧ g η ≤ 2 * G η ∧
      |derivWithin d I η| ≤ 2 * p η * D η ∧ |derivWithin g I η| ≤ 2 * p η * G η := by
    intro η hη
    obtain ⟨_, _, _, hde, hge, herr⟩ := hf η hη
    obtain ⟨hed, heg, hdp, hgp⟩ := RecessiveSelection.split_frame_error (hp η hη).le (hsmall L hL).2 herr
    exact RecessiveSelection.mode_bounds (hp η hη) (hD η hη) (hG η hη) hde hge hed heg hdp hgp
  have hn1 : 1 ≤ n := (by norm_num : 1 ≤ (2 : ℕ)).trans (hN.trans hn)
  obtain ⟨hΨ, hΨODE⟩ := inward_langer_closed_of_minimum hn1 hU hmin hLT hTR hp
  have hV : ContinuousOn (fun η => p η ^ 2 + (β : ℝ) * Φ η ^ 2) I :=
    (hpc.continuousOn.pow 2).add (continuousOn_const.mul (hΦ.continuousOn.pow 2))
  have hrep := FiniteWeberBasis.representation_from_wronskians hLT
    (fun η => p η ^ 2 + (β : ℝ) * Φ η ^ 2) d g Ψ hV hd hg hΨ
    (fun η hη => (hODE η hη).1) (fun η hη => (hODE η hη).2)
    (fun η hη => (hΨODE η hη).1) hnorm.2.2.2
  refine ⟨hLT, hTR, hpc, ?_, ?_⟩
  · intro η hη
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hmodes η hη
    exact ⟨(hraw η hη).2.2.1, (hraw η hη).2.2.2.2.1,
      (hf η hη).2.1, (hf η hη).2.2.1, hrep η hη, h₁, h₂, h₃, h₄⟩
  have hL1 : 1 ≤ L := hLb.trans (hLb₀.trans hL)
  have hDT : D T ≤ Real.exp (-S T) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (RecessiveSelection.model_amplitude_le_one (hraw T hright).2.2.1).2 (Real.exp_pos (-S T)).le
  have hdT : |d T| ≤ Real.exp (-S T) := by
    rw [abs_of_pos (hf T hright).2.1, hnorm.1]
    exact hDT
  have hdpT : |derivWithin d I T| ≤ 2 * p T * Real.exp (-S T) :=
    (hmodes T hright).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hDT (by positivity))
  have hgL : g L ≤ 1 := by
    have h := (hmodes L hleft).2.2.2.1
    have hmodel : 2 * G L = (Real.sqrt (p L))⁻¹ := by
      simp only [G, S, intervalIntegral.integral_same, Real.exp_zero, mul_one]
      ring
    rw [hmodel] at h
    exact h.trans (RecessiveSelection.model_amplitude_le_one (hraw L hleft).2.2.1).2
  exact terminal_wronskian_of_minimum hn1 hU hmin hL1 hLT hTR (hraw T hright).2.1 hK
    hp (hraw T hright).2.2.1 (hraw T hright).2.2.2.1 (hraw T hright).2.2.2.2.1
    (hraw T hright).2.2.2.2.2 d hd (fun η hη => (hODE η hη).1) hdT hdpT (g L) hgL

end GiantVortex.RadialFiniteWeber
end
