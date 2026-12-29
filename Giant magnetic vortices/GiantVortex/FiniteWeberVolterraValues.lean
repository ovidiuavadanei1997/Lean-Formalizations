module

public import GiantVortex.FiniteWeberVolterraKernel
public import GiantVortex.FiniteWeberVolterraFTC
import Mathlib.Tactic.Ring

/-! Two-primitive factorizations of the finite terminal and initial integrals. -/

public section

open Set Real MeasureTheory
open GiantVortex.FiniteWeber

namespace GiantVortex.FiniteWeberVolterra

@[expose] noncomputable def density (p E f : ℝ → ℝ) (s : ℝ) : ℝ :=
  E s * f s / (2 * p s)

@[expose] noncomputable def weightedDensity (p E f : ℝ → ℝ)
    (a r s : ℝ) : ℝ := exp (r * action p a s) * density p E f s

@[expose] noncomputable def terminalValue (p E f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (∫ s in x..b, density p E f s) -
    exp (2 * action p a x) * ∫ s in x..b, weightedDensity p E f a (-2) s

@[expose] noncomputable def initialValue (p E f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  (∫ s in a..x, density p E f s) -
    exp (-2 * action p a x) * ∫ s in a..x, weightedDensity p E f a 2 s

theorem continuousOn_density {p E f : ℝ → ℝ} {a b : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ x ∈ Icc a b, 0 < p x) :
    ContinuousOn (density p E f) (Icc a b) := by
  exact (hE.mul hf).div (continuousOn_const.mul hp)
    (fun x hx => mul_ne_zero (ne_of_gt zero_lt_two) (hp0 x hx).ne')

theorem continuousOn_weightedDensity {p E f : ℝ → ℝ} {a b : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ x ∈ Icc a b, 0 < p x)
    (r : ℝ) : ContinuousOn (weightedDensity p E f a r) (Icc a b) := by
  exact (continuous_exp.comp_continuousOn (continuousOn_const.mul
    (HasDerivWithinAt.continuousOn (fun x hx => hasDerivWithinAt_action p hp hx)))).mul
      (continuousOn_density hp hE hf hp0)

theorem continuousOn_terminalValue {p E f : ℝ → ℝ} {a b : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ x ∈ Icc a b, 0 < p x) :
    ContinuousOn (terminalValue p E f a b) (Icc a b) := by
  exact (primitive_continuousOn_left (continuousOn_density hp hE hf hp0)).sub
    ((continuous_exp.comp_continuousOn (continuousOn_const.mul
      (HasDerivWithinAt.continuousOn (fun x hx => hasDerivWithinAt_action p hp hx)))).mul
        (primitive_continuousOn_left (continuousOn_weightedDensity hp hE hf hp0 (-2))))

theorem continuousOn_initialValue {p E f : ℝ → ℝ} {a b : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ x ∈ Icc a b, 0 < p x) :
    ContinuousOn (initialValue p E f a) (Icc a b) := by
  exact (primitive_continuousOn_right (continuousOn_density hp hE hf hp0)).sub
    ((continuous_exp.comp_continuousOn (continuousOn_const.mul
      (HasDerivWithinAt.continuousOn (fun x hx => hasDerivWithinAt_action p hp hx)))).mul
        (primitive_continuousOn_right (continuousOn_weightedDensity hp hE hf hp0 2)))

theorem terminalValue_eq_integral {p E f : ℝ → ℝ} {a b x : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) :
    terminalValue p E f a b x =
      ∫ s in x..b, terminalKernel p a x s * E s * f s := by
  have hd : IntervalIntegrable (density p E f) volume x b :=
    ((continuousOn_density hp hE hf hp0).mono
      (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2
  have hw : IntervalIntegrable (weightedDensity p E f a (-2)) volume x b :=
    ((continuousOn_weightedDensity hp hE hf hp0 (-2)).mono
      (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2
  rw [terminalValue, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hd (hw.const_mul (exp (2 * action p a x)))]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [terminalKernel_factorization]
  dsimp only [density, weightedDensity]
  ring

theorem initialValue_eq_integral {p E f : ℝ → ℝ} {a b x : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hx : x ∈ Icc a b) :
    initialValue p E f a x =
      ∫ s in a..x, initialKernel p a x s * E s * f s := by
  have hd : IntervalIntegrable (density p E f) volume a x :=
    ((continuousOn_density hp hE hf hp0).mono
      (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  have hw : IntervalIntegrable (weightedDensity p E f a 2) volume a x :=
    ((continuousOn_weightedDensity hp hE hf hp0 2).mono
      (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  rw [initialValue, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hd (hw.const_mul (exp (-2 * action p a x)))]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [initialKernel_factorization]
  dsimp only [density, weightedDensity]
  ring

end GiantVortex.FiniteWeberVolterra

end
