module

public import GiantVortex.IntervalWeightedOperatorContinuity
public import GiantVortex.NonlinearLeftSourceMaps
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The literal finite nonlinear map is polynomial in the profiles and affine in amplitude. -/

noncomputable section
public section
open Set
open scoped ContDiff
namespace GiantVortex.NonlinearLeft
open IntervalC1

set_option backward.isDefEq.respectTransparency false in
theorem contDiff_finite_integral_map {K T A β : ℝ} (hKT : K ≤ T)
    (w0 w1 : C(Icc K T, ℝ)) (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0)
    (hA : 0 ≤ A) (G : C(Icc K T, ℝ)) (v : Jet K T)
    (S M : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F, jetNorm w0 w1 h0 h1 (S F) ≤ A * sourceNorm w1 h1 F)
    (hM : ∀ F, jetNorm w0 w1 h0 h1 (M F) ≤ A * sourceNorm w1 h1 F) :
    ContDiff ℝ ∞ (fun t : ℝ × (Jet K T × Jet K T) =>
      (t.1 • v + S (scalarSourceMap β G (value t.2.1) (value t.2.2)),
        M (magneticSourceMap G (value t.2.1) (value t.2.2)))) := by
  let Sc : C(Icc K T, ℝ) →L[ℝ] Jet K T :=
    ⟨S,continuous_of_weighted_bound hKT w0 w1 h0 h1 hA S hS⟩
  let Mc : C(Icc K T, ℝ) →L[ℝ] Jet K T :=
    ⟨M,continuous_of_weighted_bound hKT w0 w1 h0 h1 hA M hM⟩
  let V : Jet K T →L[ℝ] C(Icc K T, ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (jetSubmodule K T).subtypeL
  have hφ : ContDiff ℝ ∞ (fun t : ℝ × (Jet K T × Jet K T) => value t.2.1) :=
    V.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hh : ContDiff ℝ ∞ (fun t : ℝ × (Jet K T × Jet K T) => value t.2.2) :=
    V.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact ((contDiff_fst.smul_const v).add (Sc.contDiff.comp
    ((((contDiff_const.mul hh).add (hh.pow 2)).add ((hφ.pow 2).const_smul β)).mul hφ))).prodMk
      (Mc.contDiff.comp (((contDiff_const.add hh).mul (hφ.pow 2)).const_smul (2:ℝ)))

end GiantVortex.NonlinearLeft
end
