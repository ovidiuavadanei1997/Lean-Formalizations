module

public import GiantVortex.HalfLineWeightedJetConstruction
public import GiantVortex.HalfLineGaussianWeightPositivity
public import GiantVortex.ScalarMixedGaussianWeightedBound

/-! Normalized homogeneous modes in the original Gaussian weight. -/

public section
open Set
namespace GiantVortex.NonlinearLeft

theorem normalized_weight_dominates_gaussian {K x c p : ℝ}
    (hK : 1 ≤ K) (hx : K ≤ x) (hp : 0 ≤ p) :
    Real.exp (-c*(x^2-K^2)) ≤
      (1+K)^(-p)*((1+x)^p*Real.exp (-c*(x^2-K^2))) := by
  have hpow : (1+K)^p ≤ (1+x)^p :=
    Real.rpow_le_rpow (by linarith only [hK]) (by linarith only [hx]) hp
  have hscale : 1 ≤ (1+K)^(-p)*(1+x)^p := calc
    1 = ((1+K)^p)⁻¹*(1+K)^p := (inv_mul_cancel₀
      (Real.rpow_pos_of_pos (by linarith only [hK] : 0 < 1+K) p).ne').symm
    _ ≤ ((1+K)^p)⁻¹*(1+x)^p := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [Real.rpow_neg (by linarith only [hK] : 0 ≤ 1+K)]
  simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le

theorem exists_halfLine_homogeneous {K c p B : ℝ} {d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ContinuousOn dp (Ici K))
    (hbound : ∀ x ∈ Ici K, |d x| ≤ Real.exp (-c*(x^2-K^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*|d x|) :
    let ha : -1 < K := by linarith only [hK]
    ∃ z : HalfLineC1.Jet K (HalfLineGaussian.weight ha c p) (HalfLineGaussian.derivativeWeight ha c p),
      (∀ x : Ici K, HalfLineC1.value z x = d x ∧ HalfLineC1.velocity z x = dp x) ∧
      ‖z‖ ≤ (1+B)*(1+K)^(-p) := by
  intro ha
  have hb : ∀ x : Ici K, |d x| ≤ (1+K)^(-p)*HalfLineGaussian.weight ha c p x :=
    fun x => (hbound x x.property).trans (normalized_weight_dominates_gaussian hK x.property hp)
  have hb1 : ∀ x : Ici K, |dp x| ≤ (B*(1+K)^(-p))*HalfLineGaussian.derivativeWeight ha c p x := fun x => calc
    |dp x| ≤ B*(1+(x:ℝ))*|d x| := hjet x x.property
    _ ≤ B*(1+(x:ℝ))*((1+K)^(-p)*HalfLineGaussian.weight ha c p x) :=
      mul_le_mul_of_nonneg_left (hb x) (mul_nonneg hB (by linarith only [hK, (show K ≤ (x:ℝ) from x.property)]))
    _ = _ := by change B*(1+(x:ℝ))*((1+K)^(-p)*HalfLineGaussian.weight ha c p x) =
        (B*(1+K)^(-p))*((1+(x:ℝ))*HalfLineGaussian.weight ha c p x); ring
  exact (HalfLineC1.exists_jet_of_bounds (HalfLineGaussian.weight_pos ha c p)
    (HalfLineGaussian.derivativeWeight_pos ha c p) (by positivity) (mul_nonneg hB (by positivity))
    hd hdp hb hb1).imp (fun z hz => ⟨hz.1, hz.2.trans_eq (by ring)⟩)

end GiantVortex.NonlinearLeft
end
