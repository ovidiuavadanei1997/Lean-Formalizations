module

public import GiantVortex.HalfLineWeightedJetAlgebra
public import GiantVortex.HalfLineGaussianWeightPositivity
public import GiantVortex.IntervalJetCalculus
public import GiantVortex.GaussianIntervalWeight
public import GiantVortex.IntervalWeightedNorm

/-! Restriction preserves the physical jet and does not increase the exact Gaussian sum norm. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineGaussian

theorem exists_restricted_jet {K T c p : ℝ} (ha : -1 < K)
    (z : HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p)) :
    ∃ u : IntervalC1.Jet K T,
      (∀ x : Icc K T,
        IntervalC1.value u x = HalfLineC1.value z ⟨x,x.property.1⟩ ∧
        IntervalC1.velocity u x = HalfLineC1.velocity z ⟨x,x.property.1⟩) ∧
      IntervalGaussian.jetNorm ha c p u ≤ ‖z‖ := by
  have hd : ∀ x ∈ Icc K T, HasDerivWithinAt (HalfLineC1.extend (HalfLineC1.value z))
      (HalfLineC1.extend (HalfLineC1.velocity z) x) (Icc K T) x := fun x hx =>
    ((HalfLineC1.hasDerivWithinAt_extend_of_mem z.property ⟨x,hx.1⟩).congr_deriv
      (HalfLineC1.extend_coe (HalfLineC1.velocity z) ⟨x,hx.1⟩).symm).mono Icc_subset_Ici_self
  let u := IntervalC1.ofFunctions (HalfLineC1.extend (HalfLineC1.value z))
    (HalfLineC1.extend (HalfLineC1.velocity z))
    (HalfLineC1.extend (HalfLineC1.value z)).continuous.continuousOn
    (HalfLineC1.extend (HalfLineC1.velocity z)).continuous.continuousOn hd
  refine ⟨u, fun x => ⟨HalfLineC1.extend_coe (HalfLineC1.value z) ⟨x,x.property.1⟩,
    HalfLineC1.extend_coe (HalfLineC1.velocity z) ⟨x,x.property.1⟩⟩, ?_⟩
  refine (IntervalC1.jetNorm_le _ _ (IntervalGaussian.weight_pos ha c p)
    (IntervalGaussian.derivativeWeight_pos ha c p) u
    (norm_nonneg z.val.fst) (norm_nonneg z.val.snd) ?_ ?_).trans_eq (HalfLineC1.norm_eq z).symm
  · exact fun x => calc
      |IntervalC1.value u x| = |weight ha c p ⟨x,x.property.1⟩ * z.val.fst ⟨x,x.property.1⟩| :=
        congrArg abs (HalfLineC1.extend_coe (HalfLineC1.value z) ⟨x,x.property.1⟩)
      _ = weight ha c p ⟨x,x.property.1⟩ * |z.val.fst ⟨x,x.property.1⟩| := by
        rw [abs_mul, abs_of_pos (weight_pos ha c p _)]
      _ ≤ weight ha c p ⟨x,x.property.1⟩ * ‖z.val.fst‖ :=
        mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
          (z.val.fst.norm_coe_le_norm ⟨x,x.property.1⟩)) (weight_pos ha c p _).le
      _ = _ := mul_comm _ _
  · exact fun x => calc
      |IntervalC1.velocity u x| = |derivativeWeight ha c p ⟨x,x.property.1⟩ * z.val.snd ⟨x,x.property.1⟩| :=
        congrArg abs (HalfLineC1.extend_coe (HalfLineC1.velocity z) ⟨x,x.property.1⟩)
      _ = derivativeWeight ha c p ⟨x,x.property.1⟩ * |z.val.snd ⟨x,x.property.1⟩| := by
        rw [abs_mul, abs_of_pos (derivativeWeight_pos ha c p _)]
      _ ≤ derivativeWeight ha c p ⟨x,x.property.1⟩ * ‖z.val.snd‖ :=
        mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
          (z.val.snd.norm_coe_le_norm ⟨x,x.property.1⟩)) (derivativeWeight_pos ha c p _).le
      _ = _ := mul_comm _ _

end GiantVortex.HalfLineGaussian
end
