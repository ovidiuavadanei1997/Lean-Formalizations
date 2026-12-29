module

public import GiantVortex.FiniteWeberTerminalRepresentation
public import GiantVortex.FiniteWeberModelKernelNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The literal ratio d/D of an intrinsic finite frame is its bounded
normalized Volterra factor, including its actual within-domain derivative. -/

public section
open Set MeasureTheory
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberModelKernel
namespace GiantVortex.FiniteWeberVolterra

theorem terminalValue_congr_input {a b x : ℝ} {p E f g : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (hfg : EqOn f g (Icc a b)) (hx : x ∈ Icc a b) :
    terminalValue p E f a b x = terminalValue p E g a b x := by
  rw [terminalValue_eq_integral hp hE hf hp0 hx, terminalValue_eq_integral hp hE hg hp0 hx]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [hfg ⟨hx.1.trans (uIcc_of_le hx.2 ▸ hs).1, (uIcc_of_le hx.2 ▸ hs).2⟩]

theorem terminalSlope_congr_input {a b x : ℝ} {p E f g : ℝ → ℝ}
    (hfg : EqOn f g (Icc a b)) (hx : x ∈ Icc a b) :
    terminalSlope p E f a b x = terminalSlope p E g a b x := by
  rw [terminalSlope_eq_integral, terminalSlope_eq_integral]
  apply congrArg (fun z : ℝ => -(2 * p x) * z)
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [hfg ⟨hx.1.trans (uIcc_of_le hx.2 ▸ hs).1, (uIcc_of_le hx.2 ▸ hs).2⟩]

theorem normalized_factor_properties {a b : ℝ} (p W d g : ℝ → ℝ)
    (hab : a < b) (hp : ContDiffOn ℝ 2 p (Icc a b))
    (hp0 : ∀ x ∈ Icc a b, 0 < p x) (hW : ContinuousOn W (Icc a b))
    (hd : ContDiffOn ℝ 2 d (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hdODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin d (Icc a b)) (Icc a b) x = (p x ^ 2 + W x) * d x)
    (hgODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin g (Icc a b)) (Icc a b) x = (p x ^ 2 + W x) * g x)
    (hWr : d a * derivWithin g (Icc a b) a - derivWithin d (Icc a b) a * g a = 1)
    (hdb : d b = model p a (-1) 1 b)
    (hdpb : derivWithin d (Icc a b) b = derivWithin (model p a (-1) 1) (Icc a b) b)
    (hmass : (∫ x in a..b, |W x - (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x| / p x) ≤ 1 / 4) :
    let E := fun x => W x - (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x
    let f := fun x => d x / model p a (-1) 1 x
    ContDiffOn ℝ 2 f (Icc a b) ∧
      (∀ x ∈ Icc a b, d x = model p a (-1) 1 x * f x) ∧
      (∀ x ∈ Icc a b, f x = 1 + terminalValue p E f a b x) ∧
      (∀ x ∈ Icc a b, derivWithin f (Icc a b) x = terminalSlope p E f a b x) ∧
      (∀ x ∈ Icc a b, |f x| ≤ 2) := by
  dsimp only
  let E := fun x => W x - (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 +
    (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x
  let f := fun x => d x / model p a (-1) 1 x
  obtain ⟨ω, hω, hdω, hfix, hderiv, hb, _hbp⟩ := exists_correction_of_terminal_frame
    p W d g hab hp hp0 hW hd hg hdODE hgODE hWr hdb hdpb (by norm_num) le_rfl hmass
  have heq : EqOn f (fun x => 1 + ω x) (Icc a b) := by
    intro x hx
    change d x / model p a (-1) 1 x = 1 + ω x
    rw [hdω x hx, mul_div_cancel_left₀ _ (model_pos zero_lt_one (hp0 x hx)).ne']
  have hf : ContDiffOn ℝ 2 f (Icc a b) := (contDiffOn_const.add hω).congr heq
  have hE : ContinuousOn E (Icc a b) :=
    (continuousOn_amplitude_defect p W hab hp hp0 hW).congr
      (fun x hx => (amplitude_defect_eq p W hab hp hp0 hx).symm)
  refine ⟨hf, (fun x hx => (hdω x hx).trans (congrArg (fun z => model p a (-1) 1 x * z) (heq hx).symm)),
    (fun x hx => ?_), (fun x hx => ?_), fun x hx => ?_⟩
  · exact (heq hx).trans ((congrArg (fun z : ℝ => 1 + z) (hfix x hx)).trans
      (congrArg (fun z : ℝ => 1 + z)
        (terminalValue_congr_input hp.continuousOn hE hf.continuousOn
          (continuousOn_const.add hω.continuousOn) hp0 heq hx).symm))
  · rw [derivWithin_congr heq (heq hx), derivWithin_const_add, hderiv x hx]
    exact (terminalSlope_congr_input heq hx).symm
  · change |f x| ≤ 2
    rw [heq hx]
    have ha := abs_add_le (1 : ℝ) (ω x)
    rw [abs_one] at ha
    linarith only [ha, hb x hx]

end GiantVortex.FiniteWeberVolterra
end
