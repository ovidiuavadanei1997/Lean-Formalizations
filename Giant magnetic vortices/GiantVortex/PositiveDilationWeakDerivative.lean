module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Ordinary weak-test covariance under a positive dilation. This does not
assert preservation of the radial admissible class or its energy minimum. -/

public section

open Set MeasureTheory
open scoped ContDiff

namespace GiantVortex.RadialScalingOrdinary

/-- Positive dilation transports the full positive-ray weak derivative identity.
The real Bochner substitution formulas hold without integrability premises. -/
theorem weak_derivative_comp_div_pos
    (f g : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi 0 →
        (∫ r : ℝ, f r * deriv ψ r) = -(∫ r : ℝ, g r * ψ r)) :
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi 0 →
        (∫ r : ℝ, f (r / t) * deriv ψ r) =
          -(∫ r : ℝ, (g (r / t) / t) * ψ r) := by
  intro ψ hψ hcompact hsupport
  let χ : ℝ → ℝ := fun s => ψ (t * s)
  have hχsmooth : ContDiff ℝ ∞ χ :=
    hψ.comp (contDiff_const.mul contDiff_id)
  have hχcompact : HasCompactSupport χ := by
    simpa only [χ, smul_eq_mul] using hcompact.comp_smul (c := t) ht.ne'
  have hχsupport : tsupport χ ⊆ Ioi 0 := by
    intro s hs
    have hmem : t * s ∈ tsupport ψ :=
      (tsupport_comp_subset_preimage ψ (f := fun s : ℝ => t * s)
        (continuous_const.mul continuous_id)) hs
    exact pos_of_mul_pos_right (hsupport hmem) ht.le
  have hχderiv (s : ℝ) : deriv χ s = t * deriv ψ (t * s) := by
    have hd := (hψ.differentiable (by norm_num) (t * s)).hasDerivAt
    simpa only [χ, Function.comp_def, mul_comm] using
      (hd.comp s (hasDerivAt_const_mul t)).deriv
  have hcancel (r : ℝ) : t * (r / t) = r := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ ht.ne']
  have hdiv (F : ℝ → ℝ) :
      (∫ r : ℝ, F (r / t)) = t * ∫ s : ℝ, F s := by
    simpa only [abs_of_pos ht, smul_eq_mul] using Measure.integral_comp_div F t
  have hleft :
      (∫ r : ℝ, f (r / t) * deriv ψ r) = ∫ s : ℝ, f s * deriv χ s := by
    calc
      _ = ∫ r : ℝ, f (r / t) * deriv ψ (t * (r / t)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun r => by
          dsimp only
          rw [hcancel]
      _ = t * ∫ s : ℝ, f s * deriv ψ (t * s) :=
        hdiv (fun s => f s * deriv ψ (t * s))
      _ = ∫ s : ℝ, t * (f s * deriv ψ (t * s)) :=
        (integral_const_mul t (fun s => f s * deriv ψ (t * s))).symm
      _ = ∫ s : ℝ, f s * deriv χ s := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun s => by
          dsimp only
          rw [hχderiv]
          ring
  have hrightbase :
      (∫ r : ℝ, g (r / t) * ψ r) = t * ∫ s : ℝ, g s * χ s := by
    calc
      _ = ∫ r : ℝ, g (r / t) * ψ (t * (r / t)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun r => by
          dsimp only
          rw [hcancel]
      _ = t * ∫ s : ℝ, g s * ψ (t * s) :=
        hdiv (fun s => g s * ψ (t * s))
      _ = t * ∫ s : ℝ, g s * χ s := rfl
  have hright :
      (∫ r : ℝ, (g (r / t) / t) * ψ r) = ∫ s : ℝ, g s * χ s := by
    calc
      _ = ∫ r : ℝ, (g (r / t) * ψ r) / t := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun r => by ring
      _ = (∫ r : ℝ, g (r / t) * ψ r) / t :=
        integral_div t (fun r => g (r / t) * ψ r)
      _ = (t * ∫ s : ℝ, g s * χ s) / t := by rw [hrightbase]
      _ = ∫ s : ℝ, g s * χ s := mul_div_cancel_left₀ _ ht.ne'
  rw [hleft, hright]
  exact hweak χ hχsmooth hχcompact hχsupport

end GiantVortex.RadialScalingOrdinary

end
