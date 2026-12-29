module

public import GiantVortex.TerminalWKBCorrectionFromFixedPoint
public import GiantVortex.TerminalWKBModelEquation
public import GiantVortex.FiniteWeberModelKernelNormalization
import Mathlib.Tactic.NormNum

/-! The literal normalized ODE solution reconstructed from a shifted correction. -/

public section
open Set MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
open GiantVortex.FiniteWeber GiantVortex.FiniteWeberModelKernel
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator

@[expose] noncomputable def shiftedSolution (p : ℝ → ℝ) (L : ℝ)
    (v : Ici L →ᵇ ℝ) (η : ℝ) : ℝ :=
  model p L (-1) 1 η * inwardCorrection L (reflectedBCF v) η

theorem shiftedSolution_apply {L η : ℝ} (p : ℝ → ℝ) (v : Ici L →ᵇ ℝ)
    (hη : L ≤ η) :
    shiftedSolution p L v η = model p L (-1) 1 η * v (projIci L η) := by
  exact congrArg (fun z : ℝ => model p L (-1) 1 η * z) (extend_reflectedBCF v hη)

theorem shiftedSolution_properties {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (hp2 : ContDiffOn ℝ 2 p (Ici L)) (v : Ici L →ᵇ ℝ)
    (hv : ∀ y : Ici L, v y = 1 + ∫ t : ℝ in Ici 0,
      shiftedKernel p E L y (projIci 0 t) * v (projIci L (L + t))) :
    let d := shiftedSolution p L v
    let D := model p L (-1) 1
    ContDiffOn ℝ 2 d (Ici L) ∧
      (∀ η ∈ Ici L, derivWithin (derivWithin d (Ici L)) (Ici L) η =
        (p η ^ 2 + (3 / 4 : ℝ) * (derivWithin p (Ici L) η) ^ 2 / p η ^ 2 -
          (1 / 2 : ℝ) * derivWithin (derivWithin p (Ici L)) (Ici L) η / p η + E η) * d η) ∧
      Tendsto (fun η => d η / D η) atTop (𝓝 1) ∧
      (∀ η ∈ Ici L, ‖d η / D η - 1‖ ≤
        cumulativeMass (reflectedDensity p E) (-η) *
          exp (cumulativeMass (reflectedDensity p E) (-η))) := by
  obtain ⟨hf, ht, hODE, he⟩ := inwardCorrection_properties_of_fixedPoint hp hp0 hE L hi
    (hp2.of_le (by norm_num)) (reflectedBCF v) (reflectedBCF_fixedPoint hp hp0 hE L hi v hv)
  have hratio (η : ℝ) : shiftedSolution p L v η / model p L (-1) 1 η =
      inwardCorrection L (reflectedBCF v) η :=
    mul_div_cancel_left₀ _ (model_pos (by norm_num) (hp0 η)).ne'
  refine ⟨(contDiffOn_model_on (uniqueDiffOn_Ici L) hp hp2 (fun η _ => hp0 η) L (-1) 1).mul hf,
    ?_, ht.congr (fun η => (hratio η).symm), fun η hη => by simpa only [hratio] using he η hη⟩
  exact fun η hη => by
    change derivWithin (derivWithin
      (fun y => model p L (-1) 1 y * inwardCorrection L (reflectedBCF v) y) (Ici L)) (Ici L) η = _
    simpa only [shiftedSolution, ← add_sub_assoc, add_sub_cancel_left] using
      corrected_model_ode_on (uniqueDiffOn_Ici L) hp hp2 (fun y _ => hp0 y)
        (hf.sub (contDiffOn_const (c := (1 : ℝ)))) L (-1) 1 (by norm_num)
        (fun y hy => by
          simpa only [derivWithin_sub_const_fun, derivWithin_sub_const,
            ← add_sub_assoc, add_sub_cancel_left, neg_mul, mul_neg, mul_one, neg_neg] using hODE y hy) hη

end GiantVortex.TerminalWKB
end
