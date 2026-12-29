module

public import GiantVortex.PrivateFiniteLinearPicard
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Ring

/-! A strict contraction for a linear initial-value problem on any finite
interval. The interval length is unrestricted; exponential damping supplies
the small constant, rather than an assumed short-time solution. -/

public section

open Real Set MeasureTheory
open scoped NNReal

namespace GiantVortex.PrivateFiniteLinearContraction

open PrivateFiniteLinearKernel PrivateFiniteLinearPicard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem norm_weighted_integral_le {a b : ℝ} (hab : a ≤ b)
    (M : ℝ) (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (K : ℝ≥0) (hbound : ∀ s ∈ Icc a b, ‖A s‖ ≤ K)
    (f : C(Icc a b, E)) (t : Icc a b) :
    ‖∫ s : ℝ in a..(t : ℝ), Real.exp (M * (s - a)) •
      A s (f (Set.projIcc a b hab s))‖ ≤
        (∫ s : ℝ in a..(t : ℝ), Real.exp (M * (s - a))) * (K * ‖f‖) := by
  have hc := continuous_weighted_integrand hab M A hA f
  have he : Continuous (fun s : ℝ => Real.exp (M * (s - a))) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).rexp
  calc
    _ ≤ ∫ s : ℝ in a..(t : ℝ),
        ‖Real.exp (M * (s - a)) • A s (f (Set.projIcc a b hab s))‖ :=
      intervalIntegral.norm_integral_le_integral_norm t.property.1
    _ ≤ ∫ s : ℝ in a..(t : ℝ), Real.exp (M * (s - a)) * (K * ‖f‖) := by
      apply intervalIntegral.integral_mono_on t.property.1
        (hc.norm.intervalIntegrable a (t : ℝ))
        ((he.mul continuous_const).intervalIntegrable a (t : ℝ))
      intro s hs
      have hsab : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.property.2⟩
      have hv : ‖A s (f (Set.projIcc a b hab s))‖ ≤ K * ‖f‖ := by
        calc
          _ ≤ ‖A s‖ * ‖f (Set.projIcc a b hab s)‖ := (A s).le_opNorm _
          _ ≤ K * ‖f (Set.projIcc a b hab s)‖ :=
            mul_le_mul_of_nonneg_right (hbound s hsab) (norm_nonneg _)
          _ ≤ K * ‖f‖ :=
            mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) K.property
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    _ = _ := intervalIntegral.integral_mul_const _ _

theorem dampedPicard_lipschitzWith {a b : ℝ} (hab : a ≤ b)
    (M : ℝ) (hM : 0 < M) (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (K : ℝ≥0) (hbound : ∀ s ∈ Icc a b, ‖A s‖ ≤ K) (z : E) :
    LipschitzWith ⟨(K : ℝ) / M, div_nonneg K.property hM.le⟩
      (dampedPicard hab M A hA z) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm]
  apply (ContinuousMap.norm_le _
    (mul_nonneg (div_nonneg K.property hM.le) (norm_nonneg (f - g)))).mpr
  intro t
  change ‖dampedPicard hab M A hA z f t - dampedPicard hab M A hA z g t‖ ≤ _
  rw [dampedPicard_sub_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(M * ((t : ℝ) - a))) *
        ((∫ s : ℝ in a..(t : ℝ), Real.exp (M * (s - a))) * (K * ‖f - g‖)) :=
      mul_le_mul_of_nonneg_left
        (norm_weighted_integral_le hab M A hA K hbound (f - g) t) (Real.exp_pos _).le
    _ = (Real.exp (-(M * ((t : ℝ) - a))) *
        (∫ s : ℝ in a..(t : ℝ), Real.exp (M * (s - a)))) * (K * ‖f - g‖) := by
      ring
    _ ≤ (1 / M) * (K * ‖f - g‖) :=
      mul_le_mul_of_nonneg_right (damped_integral_exp_affine_le a (t : ℝ) M hM)
        (mul_nonneg K.property (norm_nonneg _))
    _ = ((K : ℝ) / M) * ‖f - g‖ := by ring

theorem exists_unique_dampedPicard_fixedPoint {a b : ℝ} (hab : a ≤ b)
    (M : ℝ) (hM : 0 < M) (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (K : ℝ≥0) (hbound : ∀ s ∈ Icc a b, ‖A s‖ ≤ K)
    (hKM : (K : ℝ) < M) (z : E) :
    ∃! f : C(Icc a b, E), f = dampedPicard hab M A hA z f := by
  have hsmall : (⟨(K : ℝ) / M, div_nonneg K.property hM.le⟩ : ℝ≥0) < 1 :=
    (div_lt_one hM).mpr hKM
  have hc : ContractingWith
      ⟨(K : ℝ) / M, div_nonneg K.property hM.le⟩
      (dampedPicard hab M A hA z) :=
    ⟨hsmall, dampedPicard_lipschitzWith hab M hM A hA K hbound z⟩
  refine ⟨hc.fixedPoint (dampedPicard hab M A hA z),
    hc.fixedPoint_isFixedPt.eq.symm, ?_⟩
  intro g hg
  exact hc.fixedPoint_unique hg.symm

end GiantVortex.PrivateFiniteLinearContraction

end
