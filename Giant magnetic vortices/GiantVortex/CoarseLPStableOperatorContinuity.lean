module

public import GiantVortex.CoarseLPParameterKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual stable coarse LP operator-norm continuity on one fixed BCF carrier.
The spatial cutoff is chosen from the published midpoint envelope before the
compact-fiber parameter neighborhood. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CoarseLPStableOperatorContinuity

local notation "E" => (Fin 4 → ℝ)

/-- Genuine norm continuity of each existing stable integral operator.
All integrability and both output-tail terms are derived, not assumed. -/
theorem continuous_stableOperator {A : Type*} [MetricSpace A] {Y δ γ C : ℝ}
    (d : A → CoarseLP.Data Y) (r : A → ℝ)
    (hδ : 0 < δ) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hδr : ∀ a : A, δ ≤ r a)
    (hγd : ∀ a : A, (d a).γ = γ) (hCd : ∀ a : A, (d a).C = C)
    (hr : Continuous r)
    (hR : Continuous (fun z : A × Ici Y => (d z.1).R (z.2 : ℝ))) (i : Fin 4) :
    Continuous (fun a : A =>
      CoarseLP.stableOperator (d a) (r a) (lt_of_lt_of_le hδ (hδr a)) i) := by
  let Lp := fun a : A => CoarseLP.stableOperator (d a) (r a)
    (lt_of_lt_of_le hδ (hδr a)) i
  let S : ℝ → ℝ := fun y =>
    (C / γ) * Real.exp (-γ * Y) * Real.exp (-δ * (y - Y) / 2) +
      (C / δ) * Real.exp (-γ * (y + Y) / 2)
  have hSnonneg (y : ℝ) : 0 ≤ S y := by dsimp only [S]; positivity
  have hValue (a : A) (w : Ici Y →ᵇ E) (y : Ici Y) :
      ‖Lp a w y‖ ≤ S (y : ℝ) * ‖w‖ := by
    change ‖∫ s in Y..(y : ℝ),
      Real.exp (-r a * ((y : ℝ) - s)) * CoarseLP.forcing (d a) w s i‖ ≤ _
    exact CoarseLPParameterKernel.stable_value_le (d a) (r a) hδ (hδr a)
      (hγd a) (hCd a) w i y
  apply continuous_iff_continuousAt.mpr
  intro b
  apply (Metric.tendsto_nhds (u := Lp) (a := Lp b)).mpr
  intro ε hε
  obtain ⟨L, hYL, hL⟩ := CoarseLPParameterTails.exists_output_cutoff
    (δ := δ) (η := 1) (γ := γ) (C := C) (Y := Y)
    hδ zero_lt_one hγ hC (by positivity : 0 < ε / 16)
  have hScut (y : ℝ) (hy : L ≤ y) : S y ≤ ε / 16 := by
    have hU : 0 ≤ C * Real.exp (-γ * y) / (1 + γ) := by positivity
    exact (le_add_of_nonneg_right hU).trans (hL y hy).le
  let ρ : ℝ := ε / (8 * (L - Y + 1))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hFinite : ρ * (L - Y) ≤ ε / 8 := by
    have hden : 0 < L - Y + 1 := by linarith
    have hFrac : (L - Y) / (L - Y + 1) ≤ 1 :=
      (div_le_one hden).mpr (by linarith)
    calc
      ρ * (L - Y) = (ε / 8) * ((L - Y) / (L - Y + 1)) := by
        dsimp only [ρ]
        field_simp [ne_of_gt hden]
      _ ≤ (ε / 8) * 1 := mul_le_mul_of_nonneg_left hFrac (by positivity)
      _ = _ := mul_one _
  filter_upwards [CoarseLPParameterKernel.eventually_kernel_on_rectangle d
    (fun a => -r a) hr.neg hR b L L ρ hρ] with a ha
  have hOp : ‖Lp a - Lp b‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ε / 2 * ‖w‖)).mpr
    intro y
    change ‖Lp a w y - Lp b w y‖ ≤ ε / 2 * ‖w‖
    by_cases hyL : L ≤ (y : ℝ)
    · calc
        _ ≤ ‖Lp a w y‖ + ‖Lp b w y‖ := norm_sub_le _ _
        _ ≤ S (y : ℝ) * ‖w‖ + S (y : ℝ) * ‖w‖ := add_le_add (hValue a w y) (hValue b w y)
        _ ≤ (ε / 16) * ‖w‖ + (ε / 16) * ‖w‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hScut _ hyL) (norm_nonneg w))
            (mul_le_mul_of_nonneg_right (hScut _ hyL) (norm_nonneg w))
        _ ≤ _ := by nlinarith [norm_nonneg w]
    · have hyL' : (y : ℝ) ≤ L := (lt_of_not_ge hyL).le
      have hInt := CoarseLPParameterKernel.interval_difference_le
        (d a) (d b) w i le_rfl y.property (lam := -r a) (nu := -r b) (y := (y : ℝ))
        (ρ := ρ) (fun s hs => (ha ⟨(y : ℝ), s⟩
          ⟨⟨y.property, hyL'⟩, ⟨hs.1, hs.2.trans hyL'⟩⟩).le)
      change ‖(∫ s in Y..(y : ℝ),
        Real.exp (-r a * ((y : ℝ) - s)) * CoarseLP.forcing (d a) w s i) -
        ∫ s in Y..(y : ℝ),
        Real.exp (-r b * ((y : ℝ) - s)) * CoarseLP.forcing (d b) w s i‖ ≤ _
      rw [Real.norm_eq_abs]
      calc
        _ ≤ ρ * ((y : ℝ) - Y) * ‖w‖ := hInt
        _ ≤ ρ * (L - Y) * ‖w‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hyL' Y) hρ.le) (norm_nonneg w)
        _ ≤ (ε / 8) * ‖w‖ := mul_le_mul_of_nonneg_right hFinite (norm_nonneg w)
        _ ≤ _ := by nlinarith [norm_nonneg w]
  rw [dist_eq_norm (Lp a) (Lp b)]
  exact hOp.trans_lt (by linarith)

end GiantVortex.CoarseLPStableOperatorContinuity

end
