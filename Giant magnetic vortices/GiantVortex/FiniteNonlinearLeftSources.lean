module

public import GiantVortex.NonlinearLeftSourceMaps
public import GiantVortex.IntervalWeightedJetPointwise
public import GiantVortex.Frozen.IntervalGaussianJetNormV1
public import GiantVortex.Frozen.IntervalGaussianSourceNormV1

/-! Weighted forcing differences on every finite left window. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

theorem finite_source_sub_bounds {K T c p B r β : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ 2 * c * K ^ 2)
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hβ : |β| ≤ 4)
    (G : C(Icc K T, ℝ)) (hG : ∀ x, |G x| ≤ B * (1 + (x : ℝ)))
    (φ h ψ k : Jet K T) :
    let ha : -1 < K := by linarith only [hK]
    let X := IntervalGaussian.jetNorm ha c p
    let Y := IntervalGaussian.sourceNorm ha c p
    let W := (1 + K) ^ p
    X φ + X h ≤ r → X ψ + X k ≤ r →
    Y (scalarSourceMap β G (value φ) (value h) - scalarSourceMap β G (value ψ) (value k)) ≤
      (2 * B * W * r + 15 * W ^ 2 * r ^ 2 / K) * (X (φ - ψ) + X (h - k)) ∧
    Y (magneticSourceMap G (value φ) (value h) - magneticSourceMap G (value ψ) (value k)) ≤
      (4 * B * W * r + 6 * W ^ 2 * r ^ 2 / K) * (X (φ - ψ) + X (h - k)) := by
  intro ha X Y W hball hball'
  have hX : ∀ z, 0 ≤ X z := fun z => jetNorm_nonneg _ _ _ _ z
  have hpoint : ∀ z : Jet K T, ∀ q : ℝ, X z ≤ q → ∀ x : Icc K T,
      |value z x| ≤ q * IntervalGaussian.weight ha c p x := fun z q hq x =>
    (abs_value_le_jetNorm _ _ (IntervalGaussian.weight_pos ha c p)
      (fun y => (IntervalGaussian.derivativeWeight_pos ha c p y).ne') z x).trans
      (mul_le_mul_of_nonneg_right hq (IntervalGaussian.weight_pos ha c p x).le)
  have hdiff : ∀ x : Icc K T,
      |value φ x - value ψ x| + |value h x - value k x| ≤
        (X (φ - ψ) + X (h - k)) * IntervalGaussian.weight ha c p x := fun x =>
    (add_le_add (hpoint (φ - ψ) _ le_rfl x) (hpoint (h - k) _ le_rfl x)).trans_eq
      (add_mul _ _ _).symm
  have hbounds : ∀ x : Icc K T,
      |value φ x| ≤ r * IntervalGaussian.weight ha c p x ∧
      |value h x| ≤ r * IntervalGaussian.weight ha c p x ∧
      |value ψ x| ≤ r * IntervalGaussian.weight ha c p x ∧
      |value k x| ≤ r * IntervalGaussian.weight ha c p x := fun x =>
    ⟨hpoint φ r ((le_add_of_nonneg_right (hX h)).trans hball) x,
      hpoint h r ((le_add_of_nonneg_left (hX φ)).trans hball) x,
      hpoint ψ r ((le_add_of_nonneg_right (hX k)).trans hball') x,
      hpoint k r ((le_add_of_nonneg_left (hX ψ)).trans hball') x⟩
  refine ⟨sourceNorm_le _ (IntervalGaussian.derivativeWeight_pos ha c p) _
    (mul_nonneg (by dsimp only [W]; positivity) (add_nonneg (hX _) (hX _))) ?_,
    sourceNorm_le _ (IntervalGaussian.derivativeWeight_pos ha c p) _
    (mul_nonneg (by dsimp only [W]; positivity) (add_nonneg (hX _) (hX _))) ?_⟩
  · exact fun x => scalarSource_weighted_sub_bound hβ hB (IntervalGaussian.weight_pos ha c p x).le
      (gaussian_weight_le hc hK hcut x.property.1) hr (zero_lt_one.trans_le hK)
      (by linarith only [x.property.1]) (hG x)
      (hbounds x).1 (hbounds x).2.1 (hbounds x).2.2.1 (hbounds x).2.2.2 (hdiff x)
  · intro x
    simpa only [ContinuousMap.sub_apply, magneticSourceMap_apply, W, IntervalGaussian.derivativeWeight, ContinuousMap.coe_mk] using
      magneticSource_weighted_sub_bound hB (IntervalGaussian.weight_pos ha c p x).le
        (gaussian_weight_le hc hK hcut x.property.1) hr (zero_lt_one.trans_le hK)
        (by linarith only [x.property.1]) (hG x)
        (hbounds x).1 (hbounds x).2.1 (hbounds x).2.2.1 (hdiff x)

end GiantVortex.NonlinearLeft
end
