module

public import GiantVortex.TerminalWKBExistence
public import GiantVortex.TerminalWKBModelEquation
public import GiantVortex.FiniteWeberModelKernelNormalization
import Mathlib.Tactic.NormNum

/-! Reconstructing a normalized solution of the scalar equation from the
constructed infinite correction. No ODE solution or terminal trace is an input. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberModelKernel
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator

theorem exists_normalized_solution {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (hp2 : ContDiffOn ℝ 2 p (Ici L)) :
    let D := model p L (-1) 1
    ∃ d : ℝ → ℝ, ContDiffOn ℝ 2 d (Ici L) ∧
      (∀ η ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) η =
        (p η ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Ici L) η) ^ 2 / p η ^ 2 -
          (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) η / p η + E η) * d η) ∧
      Tendsto (fun η => d η / D η) atTop (𝓝 1) ∧
      (∀ η ∈ Ici L, ‖d η / D η - 1‖ ≤
        cumulativeMass (reflectedDensity p E) (-η) *
          exp (cumulativeMass (reflectedDensity p E) (-η))) := by
  obtain ⟨f, hf, ht, hODE, he, _hb⟩ :=
    exists_normalized_inward_correction hp hp0 hE L hi (hp2.of_le (by norm_num))
  have hratio (η : ℝ) : model p L (-1) 1 η * f η / model p L (-1) 1 η = f η :=
    mul_div_cancel_left₀ (f η) (model_pos (by norm_num) (hp0 η)).ne'
  refine ⟨fun η => model p L (-1) 1 η * f η,
    (contDiffOn_model_on (uniqueDiffOn_Ici L) hp hp2 (fun η _ => hp0 η) L (-1) 1).mul hf,
    ?_, ht.congr (fun η => (hratio η).symm), fun η hη => by simpa only [hratio] using he η hη⟩
  exact fun η hη => by
    simpa only [← add_sub_assoc, add_sub_cancel_left] using
      corrected_model_ode_on (uniqueDiffOn_Ici L) hp hp2 (fun y _ => hp0 y)
        (hf.sub (contDiffOn_const (c := (1 : ℝ)))) L (-1) 1 (by norm_num)
        (fun y hy => by
          simpa only [derivWithin_sub_const_fun, derivWithin_sub_const,
            ← add_sub_assoc, add_sub_cancel_left, neg_mul, mul_neg, mul_one, neg_neg] using hODE y hy) hη

end GiantVortex.TerminalWKB
end
