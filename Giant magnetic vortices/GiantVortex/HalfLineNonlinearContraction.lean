module

public import GiantVortex.HalfLineNonlinearResponse

/-! Contraction estimate for the uniquely characterized half-line response pair. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open HalfLineC1 ScalarReductionOfOrder

theorem halfLine_map_sub_bound {K c p B BG β L r : ℝ} {V d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p ≤ (c / 2) * K ^ 2)
    (hB : 0 ≤ B) (hBG : 0 ≤ BG) (hβ : |β| ≤ 4)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x * d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x,
      d s / d x ≤ Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B * (1 + x) * d x)
    (hr : 0 ≤ r)
    (hLs : 8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c ≤ L)
    (hLm : 8/c^2+2/c ≤ L)
    (G : C(Ici K, ℝ)) (hG : ∀ x, |G x| ≤ BG * (1+(x : ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let W := (1+K)^p
    let Fs := fun φ h : Jet K w dw => extend (scalarSourceMap β G (value φ) (value h))
    let Fm := fun φ h : Jet K w dw => extend (magneticSourceMap G (value φ) (value h))
    ∀ v φ h ψ k : Jet K w dw, ∀ z u : Jet K w dw × Jet K w dw,
      ‖φ‖+‖h‖ ≤ r → ‖ψ‖+‖k‖ ≤ r →
      (∀ x : Ici K, value z.1 x = ScalarHalfLine.response d (companion d K) (Fs φ h) K x ∧
        value z.2 x = ∫ s in Ici (x : ℝ), (s-x)*Fm φ h s) →
      (∀ x : Ici K, value u.1 x = ScalarHalfLine.response d (companion d K) (Fs ψ k) K x ∧
        value u.2 x = ∫ s in Ici (x : ℝ), (s-x)*Fm ψ k s) →
      ‖(v+z.1)-(v+u.1)‖+‖z.2-u.2‖ ≤
        (6*L*BG*W*r/K+21*L*W^2*r^2/K^2)*(‖φ-ψ‖+‖h-k‖) := by
  intro ha w dw W Fs Fm v φ h ψ k z u hball hball' hz hu
  have hcut2 : p ≤ 2*c*K^2 := hcut.trans (by nlinarith only [mul_nonneg hc.le (sq_nonneg K)])
  obtain ⟨As, Am, _hAs, _hAm, hFs, hFm⟩ := halfLine_source_bounds hK hc hcut2 hBG hβ G hG φ h
  obtain ⟨As', Am', _hAs', _hAm', hFs', hFm'⟩ := halfLine_source_bounds hK hc hcut2 hBG hβ G hG ψ k
  have hδ := halfLine_source_sub_bounds hK hc hcut2 hBG hr hβ G hG φ h ψ k hball hball'
  have hs : ‖z.1-u.1‖ ≤ (8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c/K)*
      ((2*BG*W*r+15*W^2*r^2/K)*(‖φ-ψ‖+‖h-k‖)) :=
    ScalarHalfLine.scalar_response_sub_bound hK hc hp hcut hB (by positivity)
      hd hdp hdK hpos hratio hjet (Fs φ h).continuous.continuousOn (Fs ψ k).continuous.continuousOn
      (HalfLineGaussian.forcing_bound_extend ha _ hFs) (HalfLineGaussian.forcing_bound_extend ha _ hFs')
      (HalfLineGaussian.forcing_bound_extend ha
        (scalarSourceMap β G (value φ) (value h)-scalarSourceMap β G (value ψ) (value k))
        (fun x => (hδ x).1)) z.1 u.1
      (fun x => (hz x).1) (fun x => (hu x).1)
  have hm : ‖z.2-u.2‖ ≤ ((8/c^2+2/c)/K)*
      ((4*BG*W*r+6*W^2*r^2/K)*(‖φ-ψ‖+‖h-k‖)) :=
    GaussianHalfLine.magnetic_green_sub_bound hK hc hcut (by positivity)
      (Fm φ h).continuous.continuousOn (Fm ψ k).continuous.continuousOn
      (HalfLineGaussian.forcing_bound_extend ha _ hFm) (HalfLineGaussian.forcing_bound_extend ha _ hFm')
      (HalfLineGaussian.forcing_bound_extend ha
        (magneticSourceMap G (value φ) (value h)-magneticSourceMap G (value ψ) (value k))
        (fun x => (hδ x).2)) z.2 u.2 (fun x => (hz x).2) (fun x => (hu x).2)
  have hsum := add_le_add
    (hs.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLs (zero_le_one.trans hK))
      (by dsimp only [W]; positivity)))
    (hm.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLm (zero_le_one.trans hK))
      (by dsimp only [W]; positivity)))
  simpa only [add_sub_add_left_eq_sub] using hsum.trans_eq (by ring)

end GiantVortex.NonlinearLeft
end
