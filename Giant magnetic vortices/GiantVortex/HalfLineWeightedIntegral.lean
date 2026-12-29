module

public import GiantVortex.HalfLineWeightedJetBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Finite-interval integration is continuous on normalized half-line functions. -/

noncomputable section
public section
open Set
open scoped BoundedContinuousFunction
namespace GiantVortex.HalfLineC1

theorem norm_integral_weighted_le {a b M : ℝ} (w : C(Ici a, ℝ))
    (g : Ici a →ᵇ ℝ) (hM : ∀ t ∈ uIcc a b, ‖extend w t‖ ≤ M) :
    ‖∫ t in a..b, extend (w * g.toContinuousMap) t‖ ≤ (M * |b - a|) * ‖g‖ := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖g‖) ?_).trans_eq
    (mul_right_comm M ‖g‖ |b - a|)
  intro t ht
  exact (norm_mul (extend w t) (g ⟨max a t, le_max_left a t⟩)).le.trans
    ((mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hM t (uIoc_subset_uIcc ht)) (norm_nonneg g)))

theorem integral_weighted_add {a b : ℝ} (w : C(Ici a, ℝ)) (f g : Ici a →ᵇ ℝ) :
    (∫ t in a..b, extend (w * (f + g).toContinuousMap) t) =
      (∫ t in a..b, extend (w * f.toContinuousMap) t) +
      (∫ t in a..b, extend (w * g.toContinuousMap) t) := by
  change (∫ t in a..b, extend w t * (f ⟨max a t, le_max_left a t⟩ +
      g ⟨max a t, le_max_left a t⟩)) = _
  simpa only [extend, ContinuousMap.comp_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
    BoundedContinuousFunction.coe_toContinuousMap, mul_add] using
    intervalIntegral.integral_add
    ((extend (w * f.toContinuousMap)).continuous.intervalIntegrable a b)
    ((extend (w * g.toContinuousMap)).continuous.intervalIntegrable a b)

theorem integral_weighted_smul {a b : ℝ} (w : C(Ici a, ℝ)) (c : ℝ)
    (g : Ici a →ᵇ ℝ) :
    (∫ t in a..b, extend (w * (c • g).toContinuousMap) t) =
      c • (∫ t in a..b, extend (w * g.toContinuousMap) t) := by
  change (∫ t in a..b, extend w t * (c * g ⟨max a t, le_max_left a t⟩)) =
    c * (∫ t in a..b, extend w t * g ⟨max a t, le_max_left a t⟩)
  simp only [mul_left_comm _ c, intervalIntegral.integral_const_mul]

theorem continuous_integral_weighted {a b : ℝ} (w : C(Ici a, ℝ)) :
    Continuous (fun g : Ici a →ᵇ ℝ => ∫ t in a..b, extend (w * g.toContinuousMap) t) := by
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := a) (b := b)).bddAbove_image
    (extend w).continuous.norm.continuousOn
  exact continuous_of_linear_of_bound (𝕜 := ℝ) (integral_weighted_add w)
    (integral_weighted_smul w)
    (fun g => norm_integral_weighted_le w g (fun t ht => hM (mem_image_of_mem _ ht)))

end GiantVortex.HalfLineC1
end
