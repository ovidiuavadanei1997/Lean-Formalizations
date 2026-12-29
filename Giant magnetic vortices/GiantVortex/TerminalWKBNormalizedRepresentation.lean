module

public import GiantVortex.TerminalWKBCorrectionFromFixedPoint
public import GiantVortex.TerminalWKBRayRepresentation
public import GiantVortex.TerminalWKBModelEquation
public import GiantVortex.FiniteWeberModelKernelNormalization
public import GiantVortex.NormalizedScalarRayUniqueness
import Mathlib.Tactic.NormNum

/-! The actual infinite Volterra representation of a positive normalized
ODE solution. No integral equation is assumed for that solution. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberModelKernel
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator

theorem exists_correction_of_normalized_solution {p E d : ℝ → ℝ} {L : ℝ}
    (hp : Continuous p) (hp0 : ∀ s, 0 < p s) (hE : Continuous E)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (hp2 : ContDiffOn ℝ 2 p (Ici L)) (hd : ContDiffOn ℝ 2 d (Ici L))
    (hdpos : ∀ x ∈ Ici L, 0 < d x)
    (hdODE : ∀ x ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) x =
      (p x ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Ici L) x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) x / p x + E x) * d x)
    (hDzero : Tendsto (model p L (-1) 1) atTop (𝓝 0))
    (hdnorm : Tendsto (fun x => d x / model p L (-1) 1 x) atTop (𝓝 1)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ContDiffOn ℝ 2 f (Ici L) ∧
      (∀ x ∈ Ici L, d x = model p L (-1) 1 x * f x) ∧
      (∀ x ∈ Ici L, f x = 1 + rayValue p E f L x) ∧
      (∀ x ∈ Ici L, derivWithin f (Ici L) x = raySlope p E f L x) ∧
      (∀ x ∈ Ici L, ‖f x - 1‖ ≤ cumulativeMass (reflectedDensity p E) (-x) *
        exp (cumulativeMass (reflectedDensity p E) (-x))) ∧
      (∀ x, ‖f x‖ ≤ exp (cumulativeMass (reflectedDensity p E) (-L))) := by
  obtain ⟨w, hw, _hu, _ht, hb, _he⟩ := exists_unique_reflected_solution hp hp0 hE L hi
  have hresponse := reflected_fixedPoint_eq_response hp hp0 hE L hi w hw
  obtain ⟨hf, ht, hfODE, he⟩ := inwardCorrection_properties_of_fixedPoint
    hp hp0 hE L hi (hp2.of_le (by norm_num)) w hw
  let f := inwardCorrection L w
  let H := fun x => model p L (-1) 1 x * f x
  have hH : ContDiffOn ℝ 2 H (Ici L) :=
    (contDiffOn_model_on (uniqueDiffOn_Ici L) hp hp2 (fun x _ => hp0 x) L (-1) 1).mul hf
  have hHODE : ∀ x ∈ Ici L, derivWithin (derivWithin H (Ici L)) (Ici L) x =
      (p x ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Ici L) x) ^ 2 / p x ^ 2 -
        (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) x / p x + E x) * H x := by
    intro x hx
    simpa only [← add_sub_assoc, add_sub_cancel_left] using
      corrected_model_ode_on (uniqueDiffOn_Ici L) hp hp2 (fun y _ => hp0 y)
        (hf.sub (contDiffOn_const (c := (1 : ℝ)))) L (-1) 1 (by norm_num)
        (fun y hy => by
          simpa only [derivWithin_sub_const_fun, derivWithin_sub_const,
            ← add_sub_assoc, add_sub_cancel_left, neg_mul, mul_neg, mul_one, neg_neg] using hfODE y hy) hx
  have hratio (x : ℝ) : H x / model p L (-1) 1 x = f x :=
    mul_div_cancel_left₀ _ (model_pos (by norm_num) (hp0 x)).ne'
  have hHnorm : Tendsto (fun x => H x / model p L (-1) 1 x) atTop (𝓝 1) :=
    ht.congr (fun x => (hratio x).symm)
  have heq : EqOn H d (Ici L) :=
    NormalizedScalarRayUniqueness.eqOn_of_same_normalization hH hd hHODE hdODE hdpos
      (fun x _ => (model_pos (by norm_num) (hp0 x)).ne') hDzero hHnorm hdnorm
  exact ⟨f, continuous_inwardCorrection L w, hf, fun x hx => (heq hx).symm,
    fun x hx => inwardCorrection_eq_one_add_rayValue hp hp0 hE L hi w hresponse hx,
    fun x hx => derivWithin_inwardCorrection_eq_raySlope hp hp0 hE L hi w hresponse hx,
    he, fun x => (norm_extend_le (-L) w (-x)).trans hb⟩

end GiantVortex.TerminalWKB
end
