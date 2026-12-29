module

public import GiantVortex.LeftlinePerturbationFixedPointFamilyV1
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The Gaussian-factored coupled affine map on one complete BCF carrier.
The actual integral-operator producers provide all three norm-continuous
operator families and their numerical tail bounds. No fixed point, positivity,
normalization or uniqueness witness is supplied as an input. -/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineCoupledFixedPointFamilyV1

private theorem continuous_composed_sum {B E : Type*} [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H S M : B → E →L[ℝ] E) (hH : Continuous H) (hS : Continuous S) (hM : Continuous M) :
    Continuous (fun a => (H a).comp (S a + M a)) :=
  hH.clm_comp (hS.add hM)

private theorem composed_sum_norm_le_quarter {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H S M : E →L[ℝ] E) (hH : ‖H‖ ≤ (1 / 4 : ℝ))
    (hS : ‖S‖ ≤ (1 / 4 : ℝ)) (hM : ‖M‖ ≤ (1 / 4 : ℝ)) :
    ‖H.comp (S + M)‖ ≤ (1 / 4 : ℝ) := by
  calc
    ‖H.comp (S + M)‖ ≤ ‖H‖ * ‖S + M‖ := H.opNorm_comp_le _
    _ ≤ ‖H‖ * (‖S‖ + ‖M‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ (1 / 4 : ℝ) * (1 / 4 + 1 / 4) :=
      mul_le_mul hH (add_le_add hS hM)
        (add_nonneg (norm_nonneg S) (norm_nonneg M)) (by norm_num)
    _ ≤ (1 / 4 : ℝ) := by norm_num

/-- Actual small damped operators produce one positive continuous normalized
fixed-point family and identify EVERY finite-amplitude BCF fixed point,
including amplitude zero. Raw BCF membership remains a separate producer. -/
theorem existsUnique_continuous_coupled_fixedPoint_family
    {A : Type*} [TopologicalSpace A] {Y : ℝ}
    (H S M : A → (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ))
    (hH : Continuous H) (hS : Continuous S) (hM : Continuous M)
    (hHnorm : ∀ a, ‖H a‖ ≤ (1 / 4 : ℝ))
    (hSnorm : ∀ a, ‖S a‖ ≤ (1 / 4 : ℝ))
    (hMnorm : ∀ a, ‖M a‖ ≤ (1 / 4 : ℝ))
    (hHzero : ∀ a (F : Ici Y →ᵇ ℝ),
      Tendsto (fun r : ℝ => H a F (projIci Y r)) atTop (𝓝 (0 : ℝ))) :
    ∃! v : A → (Ici Y →ᵇ ℝ), Continuous v ∧
      (∀ a, v a = 1 + H a ((S a + M a) (v a))) ∧
      (∀ a, ‖v a‖ ≤ (4 / 3 : ℝ) ∧ ‖v a - 1‖ ≤ (1 / 3 : ℝ) ∧
        ∀ y : Ici Y, (2 / 3 : ℝ) ≤ v a y ∧ v a y ≤ (4 / 3 : ℝ)) ∧
      (∀ a, Tendsto (fun r : ℝ => v a (projIci Y r)) atTop (𝓝 (1 : ℝ))) ∧
      (∀ a (b : ℝ) (F : Ici Y →ᵇ ℝ),
        F = b • (1 : Ici Y →ᵇ ℝ) + H a ((S a + M a) F) → F = b • v a) := by
  let T : A → (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ) :=
    fun a => (H a).comp (S a + M a)
  have hTcont : Continuous T := continuous_composed_sum H S M hH hS hM
  have hTquarter (a : A) : ‖T a‖ ≤ (1 / 4 : ℝ) :=
    composed_sum_norm_le_quarter (H a) (S a) (M a) (hHnorm a) (hSnorm a) (hMnorm a)
  have hThalf (a : A) : ‖T a‖ ≤ (1 / 2 : ℝ) := (hTquarter a).trans (by norm_num)
  obtain ⟨v, hv, hunique⟩ :=
    AffineFixedPointParameterContinuity.existsUnique_continuous_affine_fixedPoints
      T hTcont hThalf (fun _ : A => (1 : Ici Y →ᵇ ℝ)) continuous_const
  refine ⟨v, ⟨hv.2, hv.1, ?_, ?_, ?_⟩, ?_⟩
  · intro a
    exact LeftlinePerturbationFixedPointFamilyV1.affine_one_quarter_bounds
      (T a) (hTquarter a) (v a) (hv.1 a)
  · intro a
    have ht : Tendsto (fun r : ℝ => 1 + H a ((S a + M a) (v a)) (projIci Y r))
        atTop (𝓝 ((1 : ℝ) + 0)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add
        (hHzero a ((S a + M a) (v a)))
    have he (r : ℝ) : v a (projIci Y r) =
        1 + H a ((S a + M a) (v a)) (projIci Y r) :=
      congrArg (fun f : Ici Y →ᵇ ℝ => f (projIci Y r)) (hv.1 a)
    simpa only [he, add_zero] using ht
  · intro a b F hF
    have hscaled : b • v a = b • (1 : Ici Y →ᵇ ℝ) + T a (b • v a) := by
      calc
        b • v a = b • (1 + T a (v a)) := congrArg (fun f : Ici Y →ᵇ ℝ => b • f) (hv.1 a)
        _ = _ := by rw [smul_add, map_smul]
    have hz : ‖F - b • v a‖ ≤ 0 := by
      simpa only [sub_self, norm_zero, zero_mul, zero_add, mul_zero] using
        LinearAffineFixedPoint.norm_sub_affine_fixedPoints_le
          (T a) (T a) (b • (1 : Ici Y →ᵇ ℝ)) (b • (1 : Ici Y →ᵇ ℝ))
          F (b • v a) (hThalf a) hF hscaled
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
  · intro z hz
    exact hunique z ⟨hz.2.1, hz.1⟩

end GiantVortex.LeftlineCoupledFixedPointFamilyV1

end
