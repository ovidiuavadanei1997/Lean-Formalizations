module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.RadialLimitEquations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import GiantVortex.TranslatedProfileSecondDerivativeLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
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

theorem c2_convergence_of_uniform_states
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
    ∀ T : ℝ, ∀ k : ℕ, k ≤ 2 → TendstoUniformlyOn
      (fun j y => (![iteratedDeriv k (Φ j) y,iteratedDeriv k (Γ j) y] : Fin 2 → ℝ))
      (fun y => (![iteratedDeriv k (fun x => W x 0) y,
        iteratedDeriv k (fun x => W x 2) y] : Fin 2 → ℝ)) atTop (Icc (-T) T) := by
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
  have hode : ∀ j y, -R j < y →
      deriv (deriv (Φ j)) y + (R j + y)⁻¹ * deriv (Φ j) y =
        Γ j y ^ 2 * Φ j y + βs j * Φ j y * (Φ j y ^ 2 - 1) ∧
      deriv (deriv (Γ j)) y + (R j + y)⁻¹ * deriv (Γ j) y -
        ((R j + y)⁻¹) ^ 2 * Γ j y = 2 * Γ j y * Φ j y ^ 2 := by
    intro j y hy
    have hpos : 0 < R j + y := by linarith only [hy]
    exact ⟨RadialTranslationCalculus.translated_scalar_equation (hreg j).1 hpos
        ((hreg j).2.2 (R j + y) hpos).1,
      RadialTranslationCalculus.translated_gauge_equation (hreg j).2.1 hpos
        ((hreg j).2.2 (R j + y) hpos).2⟩
  have hsecond := ProfileCompactness.second_derivatives_of_translated_state_limit R
    (fun j => (hR j).1) hRinf βs β hβ Φ Γ hΦ hΓ hode W hW
  obtain ⟨_hφC,_hγC,hvel,_heq⟩ :=
    interface_equations_of_uniform_states n hn hninf βs hβs B hB hβB β hβ U hU hmin W hW
  have hvalue : UniformContinuous (fun z : Fin 4 → ℝ => (![z 0,z 2] : Fin 2 → ℝ)) := by
    apply uniformContinuous_pi.mpr
    intro i
    fin_cases i
    · exact Pi.uniformContinuous_proj _ 0
    · exact Pi.uniformContinuous_proj _ 2
  have hvelocity : UniformContinuous (fun z : Fin 4 → ℝ => (![z 1,z 3] : Fin 2 → ℝ)) := by
    apply uniformContinuous_pi.mpr
    intro i
    fin_cases i
    · exact Pi.uniformContinuous_proj _ 1
    · exact Pi.uniformContinuous_proj _ 3
  intro T k hk
  interval_cases k
  · simpa only [iteratedDeriv_zero,Function.comp_def,Matrix.cons_val_zero,Matrix.cons_val_two,
      Matrix.tail_cons,Matrix.head_cons]
      using hvalue.comp_tendstoUniformlyOn (hW T)
  · simp only [iteratedDeriv_one]
    have hv : TendstoUniformlyOn
        (fun j y => (![deriv (Φ j) y,deriv (Γ j) y] : Fin 2 → ℝ))
        (fun y => (![W y 1,W y 3] : Fin 2 → ℝ)) atTop (Icc (-T) T) := by
      simpa only [Function.comp_def,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_three,
        Matrix.tail_cons,Matrix.head_cons]
        using hvelocity.comp_tendstoUniformlyOn (hW T)
    apply hv.congr_right
    intro y _hy
    change (![W y 1,W y 3] : Fin 2 → ℝ) =
      ![deriv (fun x => W x 0) y,deriv (fun x => W x 2) y]
    rw [(hvel y).1,(hvel y).2]
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hsecond T

end GiantVortex.RadialCompactness
end
