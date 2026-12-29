module

public import GiantVortex.NonlinearLeftSourceMaps
public import GiantVortex.HalfLineWeightedJetAlgebra
public import GiantVortex.HalfLineGaussianWeightPositivity

/-! The same nonlinear source estimates in the original half-line weight. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft
open HalfLineC1

theorem halfLine_source_sub_bounds {K c p B r β : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ 2 * c * K ^ 2)
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hβ : |β| ≤ 4)
    (G : C(Ici K, ℝ)) (hG : ∀ x, |G x| ≤ B * (1 + (x : ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let W := (1 + K) ^ p
    ∀ φ h ψ k : Jet K w dw, ‖φ‖ + ‖h‖ ≤ r → ‖ψ‖ + ‖k‖ ≤ r →
    ∀ x : Ici K,
      |scalarSourceMap β G (value φ) (value h) x - scalarSourceMap β G (value ψ) (value k) x| ≤
        (2 * B * W * r + 15 * W ^ 2 * r ^ 2 / K) * (‖φ - ψ‖ + ‖h - k‖) * dw x ∧
      |magneticSourceMap G (value φ) (value h) x - magneticSourceMap G (value ψ) (value k) x| ≤
        (4 * B * W * r + 6 * W ^ 2 * r ^ 2 / K) * (‖φ - ψ‖ + ‖h - k‖) * dw x := by
  intro ha w dw W φ h ψ k hball hball' x
  have hpoint : ∀ z : Jet K w dw, ∀ q : ℝ, ‖z‖ ≤ q → |value z x| ≤ q * w x :=
    fun z q hq => (show |value z x| ≤ ‖z‖ * w x from by
      simpa only [Real.norm_eq_abs, w, abs_of_pos (HalfLineGaussian.weight_pos ha c p x),
        mul_comm] using (norm_value_le z x)).trans
      (mul_le_mul_of_nonneg_right hq (HalfLineGaussian.weight_pos ha c p x).le)
  have hdiff : |value φ x - value ψ x| + |value h x - value k x| ≤
      (‖φ - ψ‖ + ‖h - k‖) * w x := by
    simpa only [value_sub, ContinuousMap.sub_apply, ← add_mul] using
      add_le_add (hpoint (φ - ψ) _ le_rfl) (hpoint (h - k) _ le_rfl)
  have hb : |value φ x| ≤ r * w x ∧ |value h x| ≤ r * w x ∧
      |value ψ x| ≤ r * w x ∧ |value k x| ≤ r * w x :=
    ⟨hpoint φ r ((le_add_of_nonneg_right (norm_nonneg h)).trans hball),
      hpoint h r ((le_add_of_nonneg_left (norm_nonneg φ)).trans hball),
      hpoint ψ r ((le_add_of_nonneg_right (norm_nonneg k)).trans hball'),
      hpoint k r ((le_add_of_nonneg_left (norm_nonneg ψ)).trans hball')⟩
  simpa only [scalarSourceMap_apply, magneticSourceMap_apply, W, w, dw,
    HalfLineGaussian.derivativeWeight, ContinuousMap.coe_mk] using
    And.intro
      (scalarSource_weighted_sub_bound hβ hB (HalfLineGaussian.weight_pos ha c p x).le
        (gaussian_weight_le hc hK hcut x.property) hr (zero_lt_one.trans_le hK)
        (x.property.trans (le_add_of_nonneg_left zero_le_one)) (hG x) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hdiff)
      (magneticSource_weighted_sub_bound hB (HalfLineGaussian.weight_pos ha c p x).le
        (gaussian_weight_le hc hK hcut x.property) hr (zero_lt_one.trans_le hK)
        (x.property.trans (le_add_of_nonneg_left zero_le_one)) (hG x) hb.1 hb.2.1 hb.2.2.1 hdiff)

theorem halfLine_source_bounds {K c p B β : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ 2 * c * K ^ 2)
    (hB : 0 ≤ B) (hβ : |β| ≤ 4)
    (G : C(Ici K, ℝ)) (hG : ∀ x, |G x| ≤ B * (1 + (x : ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    ∀ φ h : Jet K w dw, ∃ As Am : ℝ, 0 ≤ As ∧ 0 ≤ Am ∧
      (∀ x, |scalarSourceMap β G (value φ) (value h) x| ≤ As * dw x) ∧
      (∀ x, |magneticSourceMap G (value φ) (value h) x| ≤ Am * dw x) := by
  intro ha w dw φ h
  have hb := halfLine_source_sub_bounds hK hc hcut hB (add_nonneg (norm_nonneg φ) (norm_nonneg h))
    hβ G hG φ h (0 : Jet K w dw) (0 : Jet K w dw) le_rfl (by
      change ‖(0 : Jet K w dw)‖ + ‖(0 : Jet K w dw)‖ ≤ ‖φ‖ + ‖h‖
      exact (congrArg₂ (fun a b : ℝ => a+b)
        (show ‖(0 : Jet K w dw)‖ = 0 from norm_zero)
        (show ‖(0 : Jet K w dw)‖ = 0 from norm_zero)).trans_le
          (add_le_add (norm_nonneg φ) (norm_nonneg h)))
  refine ⟨(2*B*(1+K)^p*(‖φ‖+‖h‖)+15*((1+K)^p)^2*(‖φ‖+‖h‖)^2/K)*(‖φ‖+‖h‖),
    (4*B*(1+K)^p*(‖φ‖+‖h‖)+6*((1+K)^p)^2*(‖φ‖+‖h‖)^2/K)*(‖φ‖+‖h‖),
    by positivity, by positivity, ?_, ?_⟩
  · exact fun x => by simpa only [value_zero, scalarSourceMap_zero, ContinuousMap.zero_apply,
      sub_zero] using (hb x).1
  · exact fun x => by simpa only [value_zero, magneticSourceMap_zero, ContinuousMap.zero_apply,
      sub_zero] using (hb x).2

end GiantVortex.NonlinearLeft
end
