module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.TranslatedProfileLimit
import GiantVortex.RadialRadiusSequence
import GiantVortex.RadialTranslatedEquations
import GiantVortex.RadialMinimizerRegularity
import Mathlib.Tactic.Linarith

/-! A uniform state limit of actual radial minimizers has the literal
interface equations. The canonical radius escape and every radial ODE premise
are supplied by the full minimization hypothesis inside the proof. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCompactness

theorem interface_equations_of_uniform_states
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (βs : ℕ → ℝ) (hβs : ∀ j, 0 < βs j) (B : ℝ) (hB : 0 ≤ B)
    (hβB : ∀ j, βs j ≤ B) (β : ℝ) (hβ : Tendsto βs atTop (𝓝 β))
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (βs j) (U j))
    (hmin : ∀ j, ∀ V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V)
    (W : C(ℝ, Fin 4 → ℝ)) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (hβs j) (hU j) (hmin j)
    let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
    let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
    (∀ T : ℝ, TendstoUniformlyOn
      (fun j y => (![Φ j y, deriv (Φ j) y, Γ j y, deriv (Γ j) y] : Fin 4 → ℝ))
      (W : ℝ → Fin 4 → ℝ) atTop (Icc (-T) T)) →
    ContDiff ℝ 2 (fun y => W y 0) ∧ ContDiff ℝ 2 (fun y => W y 2) ∧
      (∀ y, deriv (fun x => W x 0) y = W y 1 ∧ deriv (fun x => W x 2) y = W y 3) ∧
      ∀ y, deriv (deriv (fun x => W x 0)) y =
        W y 2 ^ 2 * W y 0 + β * W y 0 * (W y 0 ^ 2 - 1) ∧
        deriv (deriv (fun x => W x 2)) y = 2 * W y 2 * W y 0 ^ 2 := by
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (hβs j) (hU j) (hmin j)
  let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
  let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
  dsimp only
  intro hW
  have hR (j : ℕ) := (radialMagneticRadius_characterization (hn j) (hβs j) (hU j) (hmin j) (R j)).mpr rfl
  have hRinf : Tendsto R atTop atTop :=
    RadialCore.tendsto_magneticRadius_of_degrees n hn hninf βs hβs B hB hβB U hU hmin
  have hreg (j : ℕ) := RadialVariation.classical_equations_of_minimum
    ((Nat.le_succ 1).trans (hn j)) (hU j) (hmin j)
  have hΦ (j : ℕ) : ContDiffOn ℝ 2 (Φ j) (Ioi (-R j)) := by
    intro y hy
    exact (RadialTranslationCalculus.contDiffAt_translate (hreg j).1
      (by linarith only [mem_Ioi.mp hy] : 0 < R j + y)).contDiffWithinAt
  have hΓ (j : ℕ) : ContDiffOn ℝ 2 (Γ j) (Ioi (-R j)) := by
    intro y hy
    exact (RadialTranslationCalculus.contDiffAt_weighted_translate (hreg j).2.1
      (by linarith only [mem_Ioi.mp hy] : 0 < R j + y)).contDiffWithinAt
  apply ProfileCompactness.interface_profiles_of_translated_state_limit R (fun j => (hR j).1)
    hRinf βs β hβ Φ Γ hΦ hΓ ?_ W hW
  intro j y hy
  have hpos : 0 < R j + y := by linarith only [hy]
  exact ⟨RadialTranslationCalculus.translated_scalar_equation (hreg j).1 hpos
      ((hreg j).2.2 (R j + y) hpos).1,
    RadialTranslationCalculus.translated_gauge_equation (hreg j).2.1 hpos
      ((hreg j).2.2 (R j + y) hpos).2⟩

end GiantVortex.RadialCompactness
end
