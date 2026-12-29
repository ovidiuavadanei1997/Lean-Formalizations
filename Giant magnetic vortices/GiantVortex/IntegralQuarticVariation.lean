module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring

/-! Exact polynomial first variation under an integral. Integrability of the
coefficients follows from five values of the polynomial, so no interchange
of differentiation and integration is assumed. -/

public section
open MeasureTheory Filter
namespace GiantVortex.RadialVariation

theorem integrable_quartic_coefficients {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E A B C D : α → ℝ}
    (hI : ∀ t : ℝ, Integrable (fun x =>
      E x + t * A x + t ^ 2 * B x + t ^ 3 * C x + t ^ 4 * D x) μ) :
    Integrable E μ ∧ Integrable A μ ∧ Integrable B μ ∧ Integrable C μ ∧ Integrable D μ := by
  have hE : Integrable E μ := (hI 0).congr (Eventually.of_forall fun x => by ring)
  refine ⟨hE, ?_, ?_, ?_, ?_⟩
  · exact (((((hI 1).sub (hI (-1))).const_mul 8).sub
      ((hI 2).sub (hI (-2)))).div_const 12).congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  · exact ((((((hI 1).add (hI (-1))).const_mul 16).sub
      ((hI 2).add (hI (-2)))).sub (hE.const_mul 30)).div_const 24).congr
        (Eventually.of_forall fun x => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  · exact ((((hI 2).sub (hI (-2))).sub
      (((hI 1).sub (hI (-1))).const_mul 2)).div_const 12).congr
        (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  · exact (((((hI 2).add (hI (-2))).sub
      (((hI 1).add (hI (-1))).const_mul 4)).add (hE.const_mul 6)).div_const 24).congr
        (Eventually.of_forall fun x => by simp only [Pi.add_apply, Pi.sub_apply]; ring)

theorem hasDerivAt_integral_quartic {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E A B C D : α → ℝ}
    (hI : ∀ t : ℝ, Integrable (fun x =>
      E x + t * A x + t ^ 2 * B x + t ^ 3 * C x + t ^ 4 * D x) μ) :
    HasDerivAt (fun t : ℝ => ∫ x, E x + t * A x + t ^ 2 * B x +
      t ^ 3 * C x + t ^ 4 * D x ∂μ) (∫ x, A x ∂μ) 0 := by
  obtain ⟨hE, hA, hB, hC, hD⟩ := integrable_quartic_coefficients hI
  have he (t : ℝ) : (∫ x, E x + t * A x + t ^ 2 * B x +
      t ^ 3 * C x + t ^ 4 * D x ∂μ) =
      (∫ x, E x ∂μ) + t * (∫ x, A x ∂μ) + t ^ 2 * (∫ x, B x ∂μ) +
        t ^ 3 * (∫ x, C x ∂μ) + t ^ 4 * (∫ x, D x ∂μ) := by
    rw [integral_add (((hE.fun_add (hA.const_mul t)).fun_add (hB.const_mul (t ^ 2))).fun_add
      (hC.const_mul (t ^ 3))) (hD.const_mul (t ^ 4)),
      integral_add ((hE.fun_add (hA.const_mul t)).fun_add (hB.const_mul (t ^ 2))) (hC.const_mul (t ^ 3)),
      integral_add (hE.fun_add (hA.const_mul t)) (hB.const_mul (t ^ 2)),
      integral_add hE (hA.const_mul t)]
    simp only [integral_const_mul]
  simp_rw [he]
  simpa using ((((hasDerivAt_const (0 : ℝ) (∫ x, E x ∂μ)).fun_add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, A x ∂μ))).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, B x ∂μ))).fun_add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const (∫ x, C x ∂μ))).fun_add
    ((hasDerivAt_pow 4 (0 : ℝ)).mul_const (∫ x, D x ∂μ))

theorem integral_linear_coefficient_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E A B C D : α → ℝ}
    (hI : ∀ t : ℝ, Integrable (fun x =>
      E x + t * A x + t ^ 2 * B x + t ^ 3 * C x + t ^ 4 * D x) μ)
    (hmin : ∀ t : ℝ, (∫ x, E x ∂μ) ≤
      ∫ x, E x + t * A x + t ^ 2 * B x + t ^ 3 * C x + t ^ 4 * D x ∂μ) :
    (∫ x, A x ∂μ) = 0 := by
  apply IsLocalMin.hasDerivAt_eq_zero _ (hasDerivAt_integral_quartic hI)
  exact Eventually.of_forall fun t => by simpa using hmin t

end GiantVortex.RadialVariation
end
