module

public import GiantVortex.PrivateFiniteLinearKernel
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The literal damped Picard map on a finite closed interval. Projection is
only an internal way to evaluate an integrand on the ambient real line. -/

public section

open Real Set MeasureTheory

namespace GiantVortex.PrivateFiniteLinearPicard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem continuous_weighted_integrand {a b : ℝ} (hab : a ≤ b) (M : ℝ)
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (f : C(Icc a b, E)) :
    Continuous (fun s : ℝ => Real.exp (M * (s - a)) •
      A s (f (Set.projIcc a b hab s))) :=
  (continuous_const.mul (continuous_id.sub continuous_const)).rexp.smul
    (hA.clm_apply (f.continuous.comp (continuous_projIcc (a := a) (b := b) (h := hab))))

@[expose] noncomputable def dampedPicard {a b : ℝ} (hab : a ≤ b) (M : ℝ)
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (z : E)
    (f : C(Icc a b, E)) : C(Icc a b, E) :=
  ⟨fun t => Real.exp (-(M * ((t : ℝ) - a))) •
      (z + ∫ s : ℝ in a..(t : ℝ), Real.exp (M * (s - a)) •
        A s (f (Set.projIcc a b hab s))),
    ((continuous_const.mul (continuous_subtype_val.sub continuous_const)).neg.rexp).smul
      (continuous_const.add
        ((intervalIntegral.differentiable_integral_of_continuous (a := a)
          (continuous_weighted_integrand hab M A hA f)).continuous.comp
            continuous_subtype_val))⟩

theorem dampedPicard_apply {a b : ℝ} (hab : a ≤ b) (M : ℝ)
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (z : E)
    (f : C(Icc a b, E)) (t : Icc a b) :
    dampedPicard hab M A hA z f t =
      Real.exp (-(M * ((t : ℝ) - a))) •
        (z + ∫ s : ℝ in a..(t : ℝ), Real.exp (M * (s - a)) •
          A s (f (Set.projIcc a b hab s))) := rfl

theorem dampedPicard_sub_apply {a b : ℝ} (hab : a ≤ b) (M : ℝ)
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (z : E)
    (f g : C(Icc a b, E)) (t : Icc a b) :
    dampedPicard hab M A hA z f t - dampedPicard hab M A hA z g t =
      Real.exp (-(M * ((t : ℝ) - a))) •
        ∫ s : ℝ in a..(t : ℝ), Real.exp (M * (s - a)) •
          A s ((f - g) (Set.projIcc a b hab s)) := by
  have hf := (continuous_weighted_integrand hab M A hA f).intervalIntegrable (μ := volume) a (t : ℝ)
  have hg := (continuous_weighted_integrand hab M A hA g).intervalIntegrable (μ := volume) a (t : ℝ)
  rw [dampedPicard_apply, dampedPicard_apply, ← smul_sub,
    add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hf hg]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [ContinuousMap.sub_apply, map_sub, smul_sub]

theorem primitive_hasDerivAt {a b : ℝ} (hab : a ≤ b) (M : ℝ)
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (z : E)
    (f : C(Icc a b, E)) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => z + ∫ s : ℝ in a..u, Real.exp (M * (s - a)) •
        A s (f (Set.projIcc a b hab s)))
      (Real.exp (M * (t - a)) • A t (f (Set.projIcc a b hab t))) t := by
  have hc := continuous_weighted_integrand hab M A hA f
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add z

end GiantVortex.PrivateFiniteLinearPicard

end
