module

public import GiantVortex.FiniteWeberVolterraValues
public import GiantVortex.FiniteWeberModelKernel

public section

open Set MeasureTheory Real
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberModelKernel

namespace GiantVortex.FiniteWeberVolterra

theorem terminalValue_eq_model_integral {a b x : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) :
    terminalValue p E f a b x = ∫ s in x..b,
      (∫ t in x..s, model p a (-1) 1 s ^ 2 / model p a (-1) 1 t ^ 2) * E s * f s := by
  rw [terminalValue_eq_integral hp hE hf hp0 hx]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc x b := by simpa only [uIcc_of_le hx.2] using hs
  dsimp only
  rw [terminal_model_kernel hp hp0 hx ⟨hx.1.trans hs'.1, hs'.2⟩ hs'.1]

theorem initialValue_eq_model_integral {a b x : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) :
    initialValue p E f a x = ∫ s in a..x,
      (∫ t in s..x, model p a 1 (1 / 2) s ^ 2 / model p a 1 (1 / 2) t ^ 2) * E s * f s := by
  rw [initialValue_eq_integral hp hE hf hp0 hx]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc a x := by simpa only [uIcc_of_le hx.1] using hs
  dsimp only
  rw [initial_model_kernel hp hp0 hx ⟨hs'.1, hs'.2.trans hx.2⟩ hs'.2]

end GiantVortex.FiniteWeberVolterra

end
