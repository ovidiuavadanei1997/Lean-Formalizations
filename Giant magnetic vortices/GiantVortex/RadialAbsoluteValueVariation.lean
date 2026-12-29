module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.NormNum

/-! Absolute-value producers for signed relaxation of the radial admissible
class. Local AC is obtained from the separate weak-H1 representative producer.
At a zero of f, differentiability of |f| and its actual local minimum suffice;
there is no nonvanishing premise and no assumed zero-set derivative lemma.
-/

public section

open Set MeasureTheory Filter
open scoped Topology

namespace GiantVortex.RadialFirstVariationOrdinary

theorem abs_absolutelyContinuousOnInterval {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => |f x|) a b := by
  simpa only [Function.comp_def, Real.norm_eq_abs] using
    (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ)).comp_absolutelyContinuousOnInterval hf

theorem abs_deriv_le_of_differentiable {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (habs : DifferentiableAt ℝ (fun y => |f y|) x) :
    |deriv (fun y => |f y|) x| ≤ |deriv f x| := by
  by_cases hz : f x = 0
  · have hm : IsLocalMin (fun y => |f y|) x :=
      Filter.Eventually.of_forall fun y => by
        change |f x| ≤ |f y|
        rw [hz, abs_zero]
        exact abs_nonneg (f y)
    have hd := hm.hasDerivAt_eq_zero habs.hasDerivAt
    rw [hd, abs_zero]
    exact abs_nonneg (deriv f x)
  · rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hd : HasDerivAt (fun y => |f y|) (-deriv f x) x := by
        simpa only [Function.comp_def, neg_one_mul] using
          (hasDerivAt_abs_neg hneg).comp x hf.hasDerivAt
      exact le_of_eq (by simpa only [abs_neg] using congrArg abs hd.deriv)
    · have hd : HasDerivAt (fun y => |f y|) (deriv f x) x := by
        simpa only [Function.comp_def, one_mul] using
          (hasDerivAt_abs_pos hpos).comp x hf.hasDerivAt
      exact (congrArg abs hd.deriv).le

theorem ac_abs_deriv_le_ae_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x : ℝ, x ∈ Icc a b → |deriv (fun y => |f y|) x| ≤ |deriv f x| := by
  have hA := abs_absolutelyContinuousOnInterval hf
  filter_upwards [hf.ae_differentiableAt, hA.ae_differentiableAt] with x hx hAx hxmem
  have hx' : x ∈ uIcc a b := by simpa only [uIcc_of_le hab] using hxmem
  exact abs_deriv_le_of_differentiable (hx hx') (hAx hx')

theorem ac_abs_deriv_memLp_two_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hL2 : MemLp (deriv f) 2 (volume.restrict (Icc a b))) :
    MemLp (deriv (fun y => |f y|)) 2 (volume.restrict (Icc a b)) := by
  have hA := abs_absolutelyContinuousOnInterval hf
  have hi : IntegrableOn (deriv (fun y => |f y|)) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hA.intervalIntegrable_deriv
  apply hL2.of_le hi.aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Icc).2
  filter_upwards [ac_abs_deriv_le_ae_Icc hab hf] with x hx hxmem
  simpa only [Real.norm_eq_abs] using hx hxmem

theorem abs_memLp_two_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    MemLp (fun x => |f x|) 2 (volume.restrict (Icc a b)) := by
  simpa only [Real.norm_eq_abs] using hf.norm

theorem ac_test_identity {f ψ : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hψ : AbsolutelyContinuousOnInterval ψ a b) (hψa : ψ a = 0) (hψb : ψ b = 0) :
    (∫ r in a..b, f r * deriv ψ r) = -(∫ r in a..b, deriv f r * ψ r) := by
  simpa only [hψa, hψb, mul_zero, sub_self, zero_sub] using
    hf.integral_mul_deriv_eq_deriv_mul hψ

theorem tendsto_abs_of_nonneg_limit {f : ℝ → ℝ} {l : Filter ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 c)) (hc : 0 ≤ c) :
    Tendsto (fun x => |f x|) l (𝓝 c) := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg hc] using hf.norm

theorem abs_radial_density_le (n β r u up uabs a ap aabs : ℝ) (hr : 0 < r)
    (hu : |uabs| ≤ |up|) (ha : |aabs| ≤ |ap|) :
    n ^ 2 / (2 * r) * aabs ^ 2 + r * uabs ^ 2 +
      n ^ 2 / r * |a| ^ 2 * |u| ^ 2 + β / 2 * r * (1 - |u| ^ 2) ^ 2 ≤
    n ^ 2 / (2 * r) * ap ^ 2 + r * up ^ 2 +
      n ^ 2 / r * a ^ 2 * u ^ 2 + β / 2 * r * (1 - u ^ 2) ^ 2 := by
  have hu2 : uabs ^ 2 ≤ up ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg uabs) (abs_nonneg up)).2 hu
  have ha2 : aabs ^ 2 ≤ ap ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg aabs) (abs_nonneg ap)).2 ha
  have hc : 0 ≤ n ^ 2 / (2 * r) :=
    div_nonneg (sq_nonneg n) (mul_nonneg (by norm_num) hr.le)
  have hk := add_le_add (mul_le_mul_of_nonneg_left ha2 hc)
    (mul_le_mul_of_nonneg_left hu2 hr.le)
  simpa only [sq_abs] using add_le_add
    (add_le_add hk (le_refl (n ^ 2 / r * a ^ 2 * u ^ 2)))
    (le_refl (β / 2 * r * (1 - u ^ 2) ^ 2))

end GiantVortex.RadialFirstVariationOrdinary

end
