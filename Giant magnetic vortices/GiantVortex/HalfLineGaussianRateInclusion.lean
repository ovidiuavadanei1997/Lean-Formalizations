module

public import GiantVortex.HalfLineReweightingLinearMap
public import GiantVortex.HalfLineGaussianWeightPositivity
public import GiantVortex.ScalarMixedGaussianWeightedBound

/-! Inclusion in a weaker Gaussian rate preserves both physical jet coordinates. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineGaussian

theorem weight_mono_rate {K c c' p : ℝ} (hK : 0 ≤ K) (hcc : c' ≤ c)
    (x : Ici K) :
    weight (by linarith only [hK] : -1 < K) c p x ≤
      weight (by linarith only [hK] : -1 < K) c' p x := by
  apply mul_le_mul_of_nonneg_left
    (ScalarMixedGaussianWeightedBound.exp_rate_mono hcc hK x.property)
    (Real.rpow_nonneg (by linarith only [hK,show K ≤ (x:ℝ) from x.property]) p)

set_option backward.isDefEq.respectTransparency false in
theorem exists_rate_inclusion {K c c' p : ℝ} (hK : 0 ≤ K) (hcc : c' ≤ c) :
    let ha : -1 < K := by linarith only [hK]
    ∃ I : HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p) →L[ℝ]
      HalfLineC1.Jet K (weight ha c' p) (derivativeWeight ha c' p),
      (∀ z x, HalfLineC1.value (I z) x = HalfLineC1.value z x ∧
        HalfLineC1.velocity (I z) x = HalfLineC1.velocity z x) ∧
      (∀ z, ‖I z‖ ≤ ‖z‖) := by
  intro ha
  obtain ⟨I,hI,_⟩ := HalfLineC1.existsUnique_reweighting
    (weight_pos ha c p) (derivativeWeight_pos ha c p)
    (weight_pos ha c' p) (derivativeWeight_pos ha c' p) zero_le_one
    (fun x => (weight_mono_rate hK hcc x).trans_eq (one_mul _).symm)
    (fun x => (mul_le_mul_of_nonneg_left (weight_mono_rate hK hcc x)
      (show 0 ≤ 1+(x:ℝ) by linarith only [hK,show K ≤ (x:ℝ) from x.property])).trans_eq
      (one_mul _).symm)
  exact ⟨I.mkContinuous 1 hI.2,hI.1,fun z => by
    change ‖I z‖ ≤ ‖z‖
    simpa only [one_mul] using hI.2 z⟩

end GiantVortex.HalfLineGaussian
end
