module

public import GiantVortex.HalfLineNonlinearGaussianEnvelope
public import GiantVortex.ScalarTruncationResidualNorm
public import GiantVortex.MagneticTruncationResidualNorm
public import GiantVortex.NonlinearSourceRestriction
public import GiantVortex.GreenForcingRestriction
public import GiantVortex.ContinuousIntervalMagneticLimit
public import GiantVortex.IntervalWeightedNormAlgebra

/-! A uniform nonlinear truncation residual on the original strong ball.
Only the sources are truncated; the homogeneous scalar mode is restricted
unchanged. The comparison norm is a sum of four separate suprema. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder IntervalC1

theorem exists_uniform_nonlinear_truncation_residual {K c p q B BG r : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hq : 0 ≤ q) (hcut : p+2 ≤ c/2*K^2)
    (hB : 0 ≤ B) (hBG : 0 ≤ BG) (hr : 0 ≤ r) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    ∃ H : ℝ, 0 ≤ H ∧ ∀ β : ℝ, |β| ≤ 4 →
      ∀ G : C(Ici K,ℝ), (∀ x, |G x| ≤ BG*(1+(x:ℝ))) →
      ∀ d dp : ℝ → ℝ,
      (∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x) →
      (∀ x ∈ Ici K, 0 < d x) →
      (∀ x ∈ Ici K, ∀ s ∈ Ici K, x ≤ s → d s/d x ≤ Real.exp (-(4*c)*(s^2-x^2))) →
      (∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x) →
      ∀ φ h : HalfLineC1.Jet K w dw, ‖φ‖+‖h‖ ≤ r → ∀ C : ℝ,
      (∀ x : Ici K, HalfLineC1.value φ x = C*d x+
        ScalarHalfLine.response d (companion d K)
          (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value φ) (HalfLineC1.value h))) K x ∧
        HalfLineC1.value h x = ∫ s in Ici (x:ℝ),(s-x)*
          HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value φ) (HalfLineC1.value h)) s) →
      ∀ T : ℝ, ∀ hKT : K < T, ∀ Gf : C(Icc K T,ℝ),
      (∀ x : Icc K T, Gf x = G ⟨x,x.property.1⟩) →
      ∀ S : C(Icc K T,ℝ) →ₗ[ℝ] Jet K T,
      (∀ F x, value (S F) x = ScalarMixedGreenCalculus.response d (companion d K)
        (IccExtend hKT.le F) K T x) →
      ∀ v φr hr : Jet K T,
      (∀ x, value v x = d x) →
      (∀ x : Icc K T, value φr x = HalfLineC1.value φ ⟨x,x.property.1⟩) →
      (∀ x : Icc K T, value hr x = HalfLineC1.value h ⟨x,x.property.1⟩) →
      IntervalGaussian.jetNorm ha c q
        ((C • v+S (scalarSourceMap β Gf (value φr) (value hr)))-φr)+
      IntervalGaussian.jetNorm ha c q
        (ContinuousIntervalMagneticLimit.linearMap hKT (magneticSourceMap Gf (value φr) (value hr))-hr) ≤
        H*Real.exp (-(c/4)*T^2) := by
  intro ha w dw
  obtain ⟨A,hA,hAb⟩ := exists_uniform_nonlinear_gaussian_envelope hK hc hcut hBG hr
  let M0 := ∫ s in Ici (1:ℝ), Real.exp (-(c/4)*s^2)
  let M1 := ∫ s in Ici (1:ℝ), s*Real.exp (-(c/4)*s^2)
  let Hs := (1/(4*c)+(B/(4*c)+1))*A*M0
  let Hm := A*(M0+M1)
  have hM0 : 0 ≤ M0 := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hM1 : 0 ≤ M1 := setIntegral_nonneg measurableSet_Ici
    (fun s hs => mul_nonneg (zero_le_one.trans hs) (Real.exp_pos _).le)
  have hHs : 0 ≤ Hs := by dsimp only [Hs]; positivity
  have hHm : 0 ≤ Hm := mul_nonneg hA (add_nonneg hM0 hM1)
  refine ⟨2*Hs+2*Hm,by positivity,?_⟩
  intro β hβ G hG d dp hd hpos hratio hjet φ h hball C hfix T hKT Gf hGf S hS v φr hr hv hφr hhr
  let Ns := scalarSourceMap β G (HalfLineC1.value φ) (HalfLineC1.value h)
  let Nm := magneticSourceMap G (HalfLineC1.value φ) (HalfLineC1.value h)
  let Nsf := scalarSourceMap β Gf (value φr) (value hr)
  let Nmf := magneticSourceMap Gf (value φr) (value hr)
  have hsbound : ∀ s ∈ Ici K, |HalfLineC1.extend Ns s| ≤
      A*Real.exp (-(3*c/2)*s^2) := by
    intro s hs
    rw [HalfLineC1.extend_coe Ns ⟨s,hs⟩]
    exact (hAb β hβ G hG φ h hball ⟨s,hs⟩).1
  have hmbound : ∀ s ∈ Ici K, |HalfLineC1.extend Nm s| ≤
      A*Real.exp (-(3*c/2)*s^2) := by
    intro s hs
    rw [HalfLineC1.extend_coe Nm ⟨s,hs⟩]
    exact (hAb β hβ G hG φ h hball ⟨s,hs⟩).2
  have hsrc := nonlinear_source_restriction (β := β) hKT.le G
    (HalfLineC1.value φ) (HalfLineC1.value h) Gf (value φr) (value hr) hGf hφr hhr
  have hs := (scalar_truncation_residual_norm hK hc hq hB hA hd hpos hratio hjet
    (HalfLineC1.extend Ns).continuous.continuousOn hsbound).2 T hKT
    ((C • v+S Nsf)-φr) (fun x => by
      change C*value v x+value (S Nsf) x-value φr x = _
      rw [hv x,hS Nsf x,hφr x,(hfix ⟨x,x.property.1⟩).1,
        scalar_response_congr_on (fun s hs => (hsrc s hs).1) x.property]
      ring)
  have hm := (magnetic_truncation_residual_norm hK hc hq hA
    (HalfLineC1.extend Nm).continuous.continuousOn hmbound).2 T hKT
    (ContinuousIntervalMagneticLimit.linearMap hKT Nmf-hr) (fun x => by
      change value (ContinuousIntervalMagneticLimit.linearMap hKT Nmf) x-value hr x = _
      rw [ContinuousIntervalMagneticLimit.value_linearMap,hhr x,(hfix ⟨x,x.property.1⟩).2,
        magnetic_response_congr_on (fun s hs => (hsrc s hs).2) x.property])
  exact (add_le_add hs hm).trans_eq (by dsimp only [Hs,Hm,M0,M1]; ring)

end GiantVortex.NonlinearLeft
end
