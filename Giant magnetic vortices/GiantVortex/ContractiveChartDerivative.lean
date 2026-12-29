module

public import GiantVortex.ContractiveLinearInverse
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! The differentiated affine-amplitude fixed-point equation and its Neumann bound. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem exists_derivative_of_contractive_chart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {r : ℝ} (v : E) (Q : E → E) (hQ : ContDiff ℝ 1 Q)
    (Z : ℝ → E) (hZ : ContDiffOn ℝ 1 Z s)
    (hinterior : ∀ C ∈ s, ‖Z C‖ < r)
    (hfix : ∀ C ∈ s, C • v+Q (Z C) = Z C)
    (hlip : ∀ z u : E, ‖z‖ ≤ r → ‖u‖ ≤ r → ‖Q z-Q u‖ ≤ (1/3:ℝ)*‖z-u‖) :
    ∃ dZ : ℝ → E, ContinuousOn dZ s ∧ ∀ C ∈ s,
      HasDerivWithinAt Z (dZ C) s C ∧
      (ContinuousLinearMap.id ℝ E-fderiv ℝ Q (Z C)) (dZ C) = v ∧
      dZ C = (ContinuousLinearMap.id ℝ E-fderiv ℝ Q (Z C)).inverse v ∧
      ‖dZ C‖ ≤ (3/2:ℝ)*‖v‖ := by
  let dZ := derivWithin Z s
  refine ⟨dZ,hZ.continuousOn_derivWithin hs le_rfl,?_⟩
  intro C hC
  have hd : HasDerivWithinAt Z (dZ C) s C :=
    (hZ.differentiableOn (by norm_num) C hC).hasDerivWithinAt
  let A := fderiv ℝ Q (Z C)
  have hD : HasFDerivAt Q A (Z C) := (hQ.differentiable_one (Z C)).hasFDerivAt
  have hball : {u : E | ‖u‖ < r} ∈ 𝓝 (Z C) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (hinterior C hC)
  have hA : ‖A‖ ≤ 1/3 := hD.le_of_lip' (by norm_num) (by
    filter_upwards [hball] with u hu
    exact hlip u (Z C) hu.le (hinterior C hC).le)
  have hsum : HasDerivWithinAt (fun t => t • v+Q (Z t)) (v+A (dZ C)) s C := by
    simpa only [one_smul, Function.comp_def, id_eq] using
      ((hasDerivWithinAt_id C s).smul_const v).fun_add (hD.comp_hasDerivWithinAt C hd)
  have heq : v+A (dZ C) = dZ C :=
    ((hsum.congr_of_mem (fun t ht => (hfix t ht).symm) hC).derivWithin (hs C hC)).symm.trans
      (hd.derivWithin (hs C hC))
  have hlinear : (ContinuousLinearMap.id ℝ E-A) (dZ C) = v := by
    change dZ C-A (dZ C) = v
    exact sub_eq_iff_eq_add.mpr heq.symm
  obtain ⟨hi, hinv⟩ := invertible_id_sub_of_norm_le_third A hA
  have hformula : dZ C = (ContinuousLinearMap.id ℝ E-A).inverse v :=
    (hi.inverse_apply_eq.mpr hlinear.symm).symm
  refine ⟨hd, hlinear, hformula, ?_⟩
  rw [hformula]
  exact ((ContinuousLinearMap.id ℝ E-A).inverse.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hinv (norm_nonneg v))

end GiantVortex.NonlinearLeft
end
