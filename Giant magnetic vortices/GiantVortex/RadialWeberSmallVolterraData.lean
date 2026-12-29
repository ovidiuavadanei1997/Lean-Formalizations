module

public import GiantVortex.RadialFiniteWeberLocalizedTail
public import GiantVortex.FiniteWeberDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A single coupling-set cutoff makes the actual finite Volterra problem
small, while retaining the localized remote-tail bound on the original window. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialFiniteWeber

theorem exists_uniform_small_volterra_data (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJord : OrdConnected J) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L → ∀ M : ℝ, L ≤ M →
    ∃ N : ℕ, ∃ hN : 2 ≤ N,
    ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
    ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
    let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
    let T := R ^ (α : ℝ)
    let I := Icc L T
    let Φ : ℝ → ℝ := fun η => U.1 (R - η)
    let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
    let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - (β : ℝ) - 1 / (4 * (R - η) ^ 2))
    let E := fun η => (β : ℝ) * Φ η ^ 2 - (3 / 4 : ℝ) * (derivWithin p I η) ^ 2 / p η ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin p I) I η / p η
    M < T ∧ T < R ∧ ContDiffOn ℝ 2 p I ∧ ContDiffOn ℝ 2 Φ I ∧
      (∀ η ∈ I, 0 < p η) ∧ ContinuousOn E I ∧
      (∀ η ∈ I, |derivWithin p I η| / p η ^ 2 ≤ 1 / 4) ∧
      (∫ η in L..T, |E η| / p η) ≤ 1 / 4 ∧
      (∫ η in M..T, |E η| / p η) ≤ C / M ^ 2 := by
  obtain ⟨L₁, _hL₁, C₁, _hC₁, hsmall⟩ := exists_uniform_symbol_error_bounds J hJ hJord
  obtain ⟨L₂, _hL₂, C₂, hC₂, htail⟩ := exists_uniform_localized_defect_tail J hJ hJord
  refine ⟨max 2 (max L₂ (max L₁ (4 * C₁ + 1))), le_max_left _ _, C₂, hC₂, ?_⟩
  intro α L hL M hLM
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hLt : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLs : L₁ ≤ L := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hLc : 4 * C₁ + 1 ≤ L := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hLpos : 0 < L := zero_lt_two.trans_le hL2
  have hquarter : C₁ / L ^ 2 ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hLpos)).mpr
    nlinarith only [hL2, hLc, sq_nonneg (L - 1)]
  obtain ⟨N₁, hN₁, hbase⟩ := hsmall α L hLs
  obtain ⟨N₂, _hN₂, hremote⟩ := htail α L hLt M hLM
  let N := max N₁ N₂
  have hN : 2 ≤ N := hN₁.trans (le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin
  let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
  let W : ℝ → ℝ := fun η => (β : ℝ) * U.1 (R - η) ^ 2
  obtain ⟨hLT, _hTR, _hpos, _hp, _hΦ, hfirst, hmass⟩ :=
    hbase β hβ n ((le_max_left _ _).trans hn) U hU hmin
  obtain ⟨hMT, hTR, hp, hΦ, hpos, hremote⟩ :=
    hremote β hβ n ((le_max_right _ _).trans hn) U hU hmin
  refine ⟨hMT, hTR, hp, hΦ, hpos, ?_,
    fun η hη => (hfirst η hη).trans hquarter, hmass.trans hquarter, hremote⟩
  exact (FiniteWeber.continuousOn_amplitude_defect _ W hLT hp hpos
    (continuousOn_const.mul (hΦ.continuousOn.pow 2))).congr
      (fun η hη => (FiniteWeber.amplitude_defect_eq _ W hLT hp hpos hη).symm)

end GiantVortex.RadialFiniteWeber
end
