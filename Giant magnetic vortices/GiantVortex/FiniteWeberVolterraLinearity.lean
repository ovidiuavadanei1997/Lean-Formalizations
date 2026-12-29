module

public import GiantVortex.FiniteWeberVolterraValues
import Mathlib.Tactic.Ring

public section

open Set MeasureTheory
open GiantVortex.FiniteWeber

namespace GiantVortex.FiniteWeberVolterra

theorem terminalValue_add {a b x : ℝ} {p E f g : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (hx : x ∈ Icc a b) :
    terminalValue p E (fun s => f s + g s) a b x =
      terminalValue p E f a b x + terminalValue p E g a b x := by
  rw [terminalValue_eq_integral (f := fun s => f s + g s) hp hE (hf.add hg) hp0 hx,
    terminalValue_eq_integral hp hE hf hp0 hx,
    terminalValue_eq_integral hp hE hg hp0 hx]
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
  have hkE := (continuousOn_terminalKernel hp hp0 x).mul hE
  have hfi := ((hkE.mul hf).mono hsub).intervalIntegrable_of_Icc (μ := volume) hx.2
  have hgi := ((hkE.mul hg).mono hsub).intervalIntegrable_of_Icc (μ := volume) hx.2
  simp_rw [mul_add]
  exact intervalIntegral.integral_add hfi hgi

theorem initialValue_add {a b x : ℝ} {p E f g : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (hx : x ∈ Icc a b) :
    initialValue p E (fun s => f s + g s) a x =
      initialValue p E f a x + initialValue p E g a x := by
  rw [initialValue_eq_integral (f := fun s => f s + g s) hp hE (hf.add hg) hp0 hx,
    initialValue_eq_integral hp hE hf hp0 hx,
    initialValue_eq_integral hp hE hg hp0 hx]
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hkE := (continuousOn_initialKernel hp hp0 x).mul hE
  have hfi := ((hkE.mul hf).mono hsub).intervalIntegrable_of_Icc (μ := volume) hx.1
  have hgi := ((hkE.mul hg).mono hsub).intervalIntegrable_of_Icc (μ := volume) hx.1
  simp_rw [mul_add]
  exact intervalIntegral.integral_add hfi hgi

theorem terminalValue_const_mul {a b x : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) (c : ℝ) :
    terminalValue p E (fun s => c * f s) a b x = c * terminalValue p E f a b x := by
  rw [terminalValue_eq_integral (f := fun s => c * f s) hp hE (hf.const_mul c) hp0 hx,
    terminalValue_eq_integral hp hE hf hp0 hx]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  ring

theorem initialValue_const_mul {a b x : ℝ} {p E f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) (c : ℝ) :
    initialValue p E (fun s => c * f s) a x = c * initialValue p E f a x := by
  rw [initialValue_eq_integral (f := fun s => c * f s) hp hE (hf.const_mul c) hp0 hx,
    initialValue_eq_integral hp hE hf hp0 hx]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  ring

end GiantVortex.FiniteWeberVolterra

end
