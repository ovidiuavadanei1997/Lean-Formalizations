module

public import GiantVortex.HalfLineNonlinearContraction
public import GiantVortex.HalfLineGaussianReweighting
public import GiantVortex.NonlinearLeftRadius

/-! The limiting comparison-norm contraction, transported through the canonical
value-preserving inclusion and proved on the original strong ball. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open HalfLineC1 ScalarReductionOfOrder

theorem halfLine_comparison_contraction {K c p q B BG β L ε : ℝ} {V d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hq : 0 ≤ q) (hcut : q ≤ (c/2)*K^2)
    (hB : 0 ≤ B) (hBG : 0 ≤ BG) (hβ : |β| ≤ 4)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x*d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x,
      d s/d x ≤ Real.exp (-(2*c)*(s^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x)
    (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hLs : 8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c ≤ L)
    (hLm : 8/c^2+2/c ≤ L)
    (hlarge : 3*(6*L*BG*ε+21*L*ε^2) ≤ K)
    (G : C(Ici K, ℝ)) (hG : ∀ x, |G x| ≤ BG*(1+(x:ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let E := Jet K (HalfLineGaussian.weight ha c p) (HalfLineGaussian.derivativeWeight ha c p)
    let Eq := Jet K (HalfLineGaussian.weight ha c q) (HalfLineGaussian.derivativeWeight ha c q)
    let Fs := fun φ h : E => extend (scalarSourceMap β G (value φ) (value h))
    let Fm := fun φ h : E => extend (magneticSourceMap G (value φ) (value h))
    ∀ I : E →ₗ[ℝ] Eq,
      (∀ z, value (I z) = value z) → (∀ z, ‖I z‖ ≤ (1+K)^(p-q)*‖z‖) →
    ∀ v φ h ψ k : E, ∀ z u : E × E,
      ‖φ‖+‖h‖ ≤ ε*(1+K)^(-p) → ‖ψ‖+‖k‖ ≤ ε*(1+K)^(-p) →
      (∀ x : Ici K, value z.1 x = ScalarHalfLine.response d (companion d K) (Fs φ h) K x ∧
        value z.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm φ h s) →
      (∀ x : Ici K, value u.1 x = ScalarHalfLine.response d (companion d K) (Fs ψ k) K x ∧
        value u.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm ψ k s) →
      ‖I ((v+z.1)-(v+u.1))‖+‖I (z.2-u.2)‖ ≤
        (1/3 : ℝ)*(‖I (φ-ψ)‖+‖I (h-k)‖) := by
  intro ha E Eq Fs Fm I hIv hIn v φ h ψ k z u hball hball' hz hu
  have hsmall : 6*L*BG*(1+K)^q*(ε*(1+K)^(-q))/K+
      21*L*((1+K)^q)^2*(ε*(1+K)^(-q))^2/K^2 ≤ 1/3 :=
    (radius_coefficient hK).trans_le (contraction_coefficient_le_third hK hL hlarge)
  have hbound := halfLine_map_sub_bound (p := q) (r := ε*(1+K)^(-q))
    hK hc hq hcut hB hBG hβ hd hdp hdK hpos hratio hjet (mul_nonneg hε (by positivity))
    hLs hLm G hG (I v) (I φ) (I h) (I ψ) (I k) (I z.1,I z.2) (I u.1,I u.2)
    (HalfLineGaussian.pair_ball_of_exponent_inclusion ha c I hIn φ h hball)
    (HalfLineGaussian.pair_ball_of_exponent_inclusion ha c I hIn ψ k hball')
    (fun x => by simpa only [hIv] using hz x)
    (fun x => by simpa only [hIv] using hu x)
  simpa only [map_sub, map_add] using hbound.trans
    (mul_le_mul_of_nonneg_right hsmall (add_nonneg (norm_nonneg _) (norm_nonneg _)))

end GiantVortex.NonlinearLeft
end
