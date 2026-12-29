module

public import GiantVortex.NonlinearBackgroundDefect
public import GiantVortex.FiniteNonlinearLeftSources

/-! The quadratic affine-background defect costs exactly two polynomial
powers in the forcing norm, while preserving the original strong ball. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

theorem finite_background_source_bounds {K T c p r β A R : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ 2*c*K^2)
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hR : 0 < R)
    (G Gm : C(Icc K T,ℝ))
    (hG : ∀ x, |G x-Gm x| ≤ A/R*(1+(x:ℝ))^2)
    (φ h : Jet K T) :
    let ha : -1 < K := by linarith only [hK]
    let X := IntervalGaussian.jetNorm ha c p
    let Yq := IntervalGaussian.sourceNorm ha c (p+2)
    X φ+X h ≤ r →
    Yq (scalarSourceMap β G (value φ) (value h)-scalarSourceMap β Gm (value φ) (value h)) ≤
      (2*A*r^2*(1+K)^p)/R ∧
    Yq (magneticSourceMap G (value φ) (value h)-magneticSourceMap Gm (value φ) (value h)) ≤
      (2*A*r^2*(1+K)^p)/R := by
  intro ha X Yq hball
  have hX : ∀ z : Jet K T, 0 ≤ X z := fun z => jetNorm_nonneg _ _ _ _ z
  have hpoint : ∀ z : Jet K T, X z ≤ r → ∀ x,
      |value z x| ≤ r*IntervalGaussian.weight ha c p x := fun z hz x =>
    (abs_value_le_jetNorm _ _ (IntervalGaussian.weight_pos ha c p)
      (fun y => (IntervalGaussian.derivativeWeight_pos ha c p y).ne') z x).trans
      (mul_le_mul_of_nonneg_right hz (IntervalGaussian.weight_pos ha c p x).le)
  have hb : ∀ x : Icc K T,
      |scalarSource β (G x) (value φ x) (value h x)-scalarSource β (Gm x) (value φ x) (value h x)| ≤
        ((2*A*r^2*(1+K)^p)/R)*IntervalGaussian.derivativeWeight ha c (p+2) x ∧
      |magneticSource (G x) (value φ x) (value h x)-magneticSource (Gm x) (value φ x) (value h x)| ≤
        ((2*A*r^2*(1+K)^p)/R)*IntervalGaussian.derivativeWeight ha c (p+2) x := by
    intro x
    have hw := IntervalGaussian.weight_pos ha c p x
    have hs := source_background_weighted_bound (β := β) (div_nonneg hA hR.le)
      (show 1 ≤ 1+(x:ℝ) by linarith only [hK,show K ≤ (x:ℝ) from x.property.1]) hr hw.le
      (gaussian_weight_le hc hK hcut x.property.1) (hG x)
      (hpoint φ ((le_add_of_nonneg_right (hX h)).trans hball) x)
      (hpoint h ((le_add_of_nonneg_left (hX φ)).trans hball) x)
    have hid : (1+(x:ℝ))^3*IntervalGaussian.weight ha c p x =
        IntervalGaussian.derivativeWeight ha c (p+2) x := by
      change (1+(x:ℝ))^3*((1+(x:ℝ))^p*Real.exp (-c*((x:ℝ)^2-K^2))) =
        (1+(x:ℝ))*((1+(x:ℝ))^(p+2)*Real.exp (-c*((x:ℝ)^2-K^2)))
      rw [Real.rpow_add (show 0 < 1+(x:ℝ) by linarith only [ha,show K ≤ (x:ℝ) from x.property.1]),
        Real.rpow_two]
      ring
    have he : (2*(A/R)*r^2*(1+K)^p)*((1+(x:ℝ))^3*IntervalGaussian.weight ha c p x) =
        ((2*A*r^2*(1+K)^p)/R)*IntervalGaussian.derivativeWeight ha c (p+2) x := by
      rw [hid]
      ring
    exact ⟨hs.1.trans_eq he,hs.2.trans_eq he⟩
  constructor
  · exact sourceNorm_le _ (IntervalGaussian.derivativeWeight_pos ha c (p+2)) _
      (by positivity) (fun x => by
        simpa only [ContinuousMap.sub_apply,scalarSourceMap_apply] using (hb x).1)
  · exact sourceNorm_le _ (IntervalGaussian.derivativeWeight_pos ha c (p+2)) _
      (by positivity) (fun x => by
        simpa only [ContinuousMap.sub_apply,magneticSourceMap_apply] using (hb x).2)

end GiantVortex.NonlinearLeft
end
