module

public import GiantVortex.PrivateWeberKernelContinuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp

/-!
# Joint parameter continuity of the actual finite model kernel

The carrier uses one fixed positive ray before the parameter varies. The only
clamp below that ray is a local proof extension for finite-primitive continuity;
the exported kernel remains the exact literal existing kernel, including its
zero region and diagonal. No model state or operator continuity is assumed.
-/

public section

open Real Set MeasureTheory

namespace GiantVortex.LeftlineUniformModelKernelContinuityV1

/-- The literal normalized model weight is jointly continuous in its parameter
and in the reflected variable on one fixed positive ray. -/
theorem weight_parameter_continuous {X : ℝ} (hX : 0 < X) :
    Continuous (fun p : ℝ × Ici X =>
      PrivateWeberModelKernel.weight p.1 (-(p.2 : ℝ))) := by
  have hb : Continuous (fun p : ℝ × Ici X => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have he : Continuous (fun p : ℝ × Ici X => (p.1 - 1) / 2) :=
    (continuous_fst.sub continuous_const).div_const 2
  have hp : Continuous (fun p : ℝ × Ici X => (p.2 : ℝ) ^ ((p.1 - 1) / 2)) :=
    hb.rpow he (fun p => Or.inl (hX.trans_le p.2.property).ne')
  have hg : Continuous (fun p : ℝ × Ici X => exp (-((p.2 : ℝ) ^ 2) / 4)) := by
    fun_prop
  apply (hp.mul hg).congr
  intro p
  simp only [Pi.mul_apply, PrivateWeberModelKernel.weight, neg_neg, neg_sq]

/-- A proof-only clamped inverse-square density is jointly continuous globally.
It agrees with the literal density everywhere on the fixed positive ray. -/
theorem clamped_inverse_square_parameter_continuous {X : ℝ} (hX : 0 < X) :
    Continuous (fun p : ℝ × ℝ =>
      PrivateWeberModelKernel.inverseSquare p.1 (-max p.2 X)) := by
  have hm : Continuous (fun p : ℝ × ℝ =>
      (p.1, (⟨max p.2 X, le_max_right _ _⟩ : Ici X))) :=
    continuous_fst.prodMk ((continuous_snd.max continuous_const).subtype_mk _)
  have hw : Continuous (fun p : ℝ × ℝ =>
      PrivateWeberModelKernel.weight p.1 (-max p.2 X)) :=
    (weight_parameter_continuous hX).comp hm
  change Continuous (fun p : ℝ × ℝ =>
    (PrivateWeberModelKernel.weight p.1 (-max p.2 X) ^ 2)⁻¹)
  exact (hw.pow 2).inv₀ (fun p => pow_ne_zero 2
    (PrivateWeberModelKernel.weight_pos p.1
      (neg_neg_of_pos (hX.trans_le (le_max_right p.2 X)))).ne')

/-- The actual finite primitive varies continuously with parameter and endpoint;
the auxiliary clamped integrand is removed by equality on the full interval. -/
theorem finite_primitive_parameter_continuous {X : ℝ} (hX : 0 < X) :
    Continuous (fun p : ℝ × Ici X =>
      PrivateWeberKernelContinuity.finitePrimitive p.1 X (p.2 : ℝ)) := by
  let f : ℝ → ℝ → ℝ := fun ν r =>
    PrivateWeberModelKernel.inverseSquare ν (-max r X)
  have hf : Continuous f.uncurry := clamped_inverse_square_parameter_continuous hX
  have hF : Continuous (fun p : ℝ × ℝ => ∫ r : ℝ in X..p.2, f p.1 r) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) hf
  have hm : Continuous (fun p : ℝ × Ici X => (p.1, (p.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hg : Continuous (fun p : ℝ × Ici X =>
      ∫ r : ℝ in X..(p.2 : ℝ), f p.1 r) := hF.comp hm
  apply hg.congr
  intro p
  change (∫ r : ℝ in X..(p.2 : ℝ),
      PrivateWeberModelKernel.inverseSquare p.1 (-max r X)) =
    ∫ r : ℝ in X..(p.2 : ℝ), PrivateWeberModelKernel.inverseSquare p.1 (-r)
  apply intervalIntegral.integral_congr
  intro r hr
  have hrX : X ≤ r := by
    rw [uIcc_of_le p.2.property] at hr
    exact hr.1
  change PrivateWeberModelKernel.inverseSquare p.1 (-max r X) =
    PrivateWeberModelKernel.inverseSquare p.1 (-r)
  rw [max_eq_left hrX]

/-- Joint continuity in the parameter and BOTH reflected spatial variables of
the exact literal kernel on a fixed ray, including the diagonal/zero region. -/
theorem actual_kernel_parameter_joint_continuous {X : ℝ} (hX : 0 < X) :
    Continuous (fun p : ℝ × (Ici X × Ici X) =>
      PrivateWeberModelKernel.kernel p.1 (-(p.2.1 : ℝ)) (-(p.2.2 : ℝ))) := by
  have hν : Continuous (fun p : ℝ × (Ici X × Ici X) => p.1) := continuous_fst
  have hx : Continuous (fun p : ℝ × (Ici X × Ici X) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hs : Continuous (fun p : ℝ × (Ici X × Ici X) => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hW := (weight_parameter_continuous hX).comp (hν.prodMk hs)
  have hPs := (finite_primitive_parameter_continuous hX).comp (hν.prodMk hs)
  have hPx := (finite_primitive_parameter_continuous hX).comp (hν.prodMk hx)
  have hc : Continuous (fun p : ℝ × (Ici X × Ici X) =>
      PrivateWeberModelKernel.weight p.1 (-(p.2.2 : ℝ)) ^ 2 *
        max (PrivateWeberKernelContinuity.finitePrimitive p.1 X (p.2.2 : ℝ) -
          PrivateWeberKernelContinuity.finitePrimitive p.1 X (p.2.1 : ℝ)) 0) :=
    (hW.pow 2).mul ((hPs.sub hPx).max continuous_const)
  apply hc.congr
  intro p
  exact (PrivateWeberKernelContinuity.kernel_max_identity p.1 hX
    (hX.trans_le p.2.1.property) (hX.trans_le p.2.2.property)).symm

end GiantVortex.LeftlineUniformModelKernelContinuityV1

end
