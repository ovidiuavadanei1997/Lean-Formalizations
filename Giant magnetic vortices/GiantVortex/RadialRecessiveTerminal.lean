module

public import GiantVortex.RadialRecessiveSolution
public import GiantVortex.RecessiveTerminalNumeric
public import GiantVortex.FiniteWeberBasis
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true minimizer jet and Wronskian at the moving terminal endpoint. -/

public section
open Set
namespace GiantVortex.RadialFiniteWeber

/-- Actual scalar clearing-out gives the terminal transformed jet, retaining
its square-root radius loss before Gaussian absorption. -/
theorem langer_terminal_jet_of_minimum {n : ℕ} {β R L T K c pT : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hL : 1 ≤ L) (hLT : L < T) (hTR : T < R) (hr : 1 ≤ R - T)
    (hK : 1 ≤ K) (hp : 1 ≤ pT) (hscale : T ≤ K * pT)
    (hclear : U.1 (R - T) + |deriv (fun η => U.1 (R - η)) T| / (1 + T) ≤
      K * Real.exp (-c * T ^ 2)) :
    let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * U.1 (R - η)
    |Ψ T| + |derivWithin Ψ (Icc L T) T| / pT ≤
      4 * K ^ 2 * Real.sqrt R * Real.exp (-c * T ^ 2) := by
  obtain ⟨hφ, _, _⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  have hΨ := inward_langer_contDiffOn R hφ
  have hj := (closed_jets_eq_deriv hLT hTR hΨ T ⟨hLT.le, le_rfl⟩).1.trans
    (inward_langer_deriv hφ hTR)
  have hs : 1 ≤ Real.sqrt (R - T) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hr
  have hT1 : 1 ≤ T := hL.trans hLT.le
  have hφ0 := (hU.2.2.2.1 (R - T) (sub_pos.mpr hTR)).1
  have hjet := RecessiveSelection.langer_jet_bound hs hp hT1 hK hscale hφ0 hclear
  dsimp only
  rw [hj]
  calc
    _ ≤ 4 * K * Real.sqrt (R - T) * (K * Real.exp (-c * T ^ 2)) := hjet
    _ = 4 * K ^ 2 * Real.sqrt (R - T) * Real.exp (-c * T ^ 2) := by ring
    _ ≤ _ := by
      gcongr
      exact sub_le_self R (zero_le_one.trans hT1)

/-- Evaluation of the genuine coefficient Wronskian at the moving endpoint
leaves only a fixed polynomial radius loss and the two exponential factors. -/
theorem terminal_wronskian_of_minimum {n : ℕ} {β R L T K c σ : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hL : 1 ≤ L) (hLT : L < T) (hTR : T < R) (hr : 1 ≤ R - T) (hK : 1 ≤ K) :
    let I := Icc L T
    let Φ : ℝ → ℝ := fun η => U.1 (R - η)
    let p : ℝ → ℝ := fun η => Real.sqrt (((n : ℝ) / (R - η) * U.2 (R - η)) ^ 2 -
      β - 1 / (4 * (R - η) ^ 2))
    let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * Φ η
    (∀ η ∈ I, 0 < p η) → 1 ≤ p T → T ≤ K * p T → p T ≤ K * T →
    (Φ T + |deriv Φ T| / (1 + T) ≤ K * Real.exp (-c * T ^ 2)) →
    ∀ d : ℝ → ℝ, ContDiffOn ℝ 2 d I →
    (∀ η ∈ I, derivWithin (derivWithin d I) I η = (p η ^ 2 + β * Φ η ^ 2) * d η) →
    |d T| ≤ Real.exp (-σ) → |derivWithin d I T| ≤ 2 * p T * Real.exp (-σ) →
    ∀ gL : ℝ, gL ≤ 1 →
      |d L * derivWithin Ψ I L - derivWithin d I L * Ψ L| * gL ≤
        12 * K ^ 3 * R ^ 2 * Real.exp (-σ) * Real.exp (-c * T ^ 2) := by
  dsimp only
  intro hp hpT hscale hpupper hclear d hd hdODE hdT hdpT gL hgL
  let p : ℝ → ℝ := fun η => Real.sqrt (((n : ℝ) / (R - η) * U.2 (R - η)) ^ 2 -
    β - 1 / (4 * (R - η) ^ 2))
  let Φ : ℝ → ℝ := fun η => U.1 (R - η)
  let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * Φ η
  have hT1 : 1 ≤ T := hL.trans hLT.le
  have hR1 : 1 ≤ R := hT1.trans hTR.le
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨hΨ, hΨODE⟩ := inward_langer_closed_of_minimum hn hU hmin hLT hTR hp
  have hW := FiniteWeberBasis.wronskian_eq_on_Icc_of_contDiffOn hLT
    (fun η => p η ^ 2 + β * Φ η ^ 2) d Ψ hd hΨ hdODE (fun η hη => (hΨODE η hη).1)
    (x := L) (y := T) ⟨le_rfl, hLT.le⟩ ⟨hLT.le, le_rfl⟩
  have hjet := langer_terminal_jet_of_minimum hn hU hmin hL hLT hTR hr hK hpT hscale hclear
  rw [hW]
  calc
    _ ≤ 3 * p T * Real.exp (-σ) *
        (4 * K ^ 2 * Real.sqrt R * Real.exp (-c * T ^ 2)) :=
      RecessiveSelection.terminal_wronskian_bound (zero_lt_one.trans_le hpT)
        (Real.exp_pos _).le hgL hdT hdpT hjet
    _ ≤ 3 * (K * R) * Real.exp (-σ) *
        (4 * K ^ 2 * R * Real.exp (-c * T ^ 2)) := by
      gcongr
      · exact hpupper.trans (mul_le_mul_of_nonneg_left hTR.le hK0)
      · exact Real.sqrt_le_self_iff.mpr (Or.inr hR1)
    _ = _ := by ring

end GiantVortex.RadialFiniteWeber
end
