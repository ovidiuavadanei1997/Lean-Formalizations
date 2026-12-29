module

public import GiantVortex.LinearAffineFixedPoint
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Parameter continuity of actual unique affine fixed points on a common
complete vector space. No fixed point or continuity witness is a premise. -/

public section

open Filter
open scoped Topology

namespace GiantVortex.AffineFixedPointParameterContinuity

variable {A E : Type*} [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A continuous family of uniformly contracting affine maps produces one
continuous family of their unrestricted actual fixed points. -/
theorem existsUnique_continuous_affine_fixedPoints
    (L : A → E →L[ℝ] E) (hL : Continuous L)
    (hNorm : ∀ a : A, ‖L a‖ ≤ (1 / 2 : ℝ))
    (h : A → E) (hh : Continuous h) :
    ∃! x : A → E, (∀ a : A, x a = h a + L a (x a)) ∧ Continuous x := by
  classical
  have hex (a : A) : ∃! x : E, x = h a + L a x :=
    LinearAffineFixedPoint.existsUnique_affine_fixedPoint (L a) (h a) (hNorm a)
  let x : A → E := fun a => Classical.choose (hex a)
  have hx (a : A) : x a = h a + L a (x a) := (Classical.choose_spec (hex a)).1
  have hcont : Continuous x := by
    apply continuous_iff_continuousAt.mpr
    intro b
    change Tendsto x (𝓝 b) (𝓝 (x b))
    apply (Metric.tendsto_nhds (u := x) (f := 𝓝 b) (a := x b)).mpr
    intro ε hε
    let R : A → ℝ := fun a =>
      2 * (‖h a - h b‖ + ‖L a - L b‖ * ‖x b‖)
    have hR : Continuous R := continuous_const.mul
      (((hh.sub continuous_const).norm).add
        (((hL.sub continuous_const).norm).mul continuous_const))
    have hRb : R b = 0 := by
      simp only [R, sub_self, norm_zero, zero_mul, zero_add, mul_zero]
    have hsmall : ∀ᶠ a in 𝓝 b, R a < ε := by
      exact hR.continuousAt.eventually
        (gt_mem_nhds (by simpa only [hRb] using hε))
    filter_upwards [hsmall] with a ha
    rw [dist_eq_norm (x a) (x b)]
    exact (LinearAffineFixedPoint.norm_sub_affine_fixedPoints_le
      (L a) (L b) (h a) (h b) (x a) (x b) (hNorm a) (hx a) (hx b)).trans_lt ha
  refine ⟨x, ⟨hx, hcont⟩, ?_⟩
  intro y hy
  funext a
  exact (Classical.choose_spec (hex a)).2 (y a) (hy.1 a)

end GiantVortex.AffineFixedPointParameterContinuity

end
