module

public import GiantVortex.PhysicalGreenDifference
public import GiantVortex.PhysicalChartComparisonAbsorption
public import GiantVortex.ScalarEndpointCorrection
public import GiantVortex.ScalarEndpointCorrectionBounds
public import GiantVortex.MagneticEndpointCorrectionJet
public import GiantVortex.GaussianEndpointCorrectionAbsorption
import Mathlib.Tactic.Positivity

/-! Gaussian control of the difference of two original nonlinear solutions,
with the endpoint defects separated by their literal homogeneous corrections. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

theorem boundary_pair_gaussian_norm_bound {K T R N β c p B ε L a cE CE : ℝ}
    (hKT : K < T) (hTR : T < R) {d dp : ℝ → ℝ}
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp ((((N/(R-x)-N*(R-x)/R^2)^2-β)-1/(4*(R-x)^2))*d x) (Icc K T) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (v : Jet K T) (hv : ∀ x : Icc K T, value v x = Real.sqrt (R-K)/Real.sqrt (R-x)*d x)
    (S Shat : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x)
    (hShat : ∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
      (∀ x, Fhalf x = (R-x)^(1/2:ℝ)*F x) ∧
      ∀ x, value (Shat F) x = (R-x)^(-1/2:ℝ)*value (S Fhalf) x)
    (M : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hM : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (M F) x = ∫ s in (x:ℝ)..T, ((s-x)-(s-x)^2/(2*(R-x)))*IccExtend hKT.le F s)
    (G : C(Icc K T, ℝ)) (hG : ∀ x, G x = N/(R-x)-N*(R-x)/R^2)
    (φ H ψ k : Jet K T)
    (hφ : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity φ))
      (velocity φ x/(R-x)+((G x+value H x)^2-β)*value φ x+β*(value φ x)^3)
      (Icc K T) (x:ℝ))
    (hψ : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity ψ))
      (velocity ψ x/(R-x)+((G x+value k x)^2-β)*value ψ x+β*(value ψ x)^3)
      (Icc K T) (x:ℝ))
    (hH : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity H))
      (velocity H x/(R-x)+value H x/(R-x)^2+2*(G x+value H x)*(value φ x)^2)
      (Icc K T) (x:ℝ))
    (hk : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity k))
      (velocity k x/(R-x)+value k x/(R-x)^2+2*(G x+value k x)*(value ψ x)^2)
      (Icc K T) (x:ℝ))
    (hleft : value φ ⟨K,le_rfl,hKT.le⟩ = value ψ ⟨K,le_rfl,hKT.le⟩)
    (hWψ : (Real.sqrt (R-T)*value ψ ⟨T,hKT.le,le_rfl⟩)*dp T-
        (Real.sqrt (R-T)*velocity ψ ⟨T,hKT.le,le_rfl⟩-
          value ψ ⟨T,hKT.le,le_rfl⟩/(2*Real.sqrt (R-T)))*d T = 0)
    (hkT : value k ⟨T,hKT.le,le_rfl⟩ = 0)
    (hkpT : velocity k ⟨T,hKT.le,le_rfl⟩ = 0)
    (hK : 1 ≤ K) (hhalf : 2*T ≤ R) (hR : 2 ≤ R) (hp : 0 ≤ p)
    (hc : 0 < c) (ha : 0 < a) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hβ : |β| ≤ 4) (hL : 0 ≤ L) (hcE : 0 ≤ cE) (hCE : 0 ≤ CE)
    (hcut : p ≤ 2*c*K^2) (hlarge : 3*(6*L*6*ε+21*L*ε^2) ≤ K)
    (hwindow : 1+T ≤ R) (hcweak : c ≤ cE/4)
    (hlog : Real.log R ≤ (cE/8)*T^2)
    (hratio : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s/d x ≤ Real.exp (-a*(s^2-x^2)))
    (hjet : ∀ x ∈ Icc K T, |dp x| ≤ B*(1+x)*d x)
    (hGbound : ∀ x, |G x| ≤ 6*(1+(x:ℝ))) :
    let hK' : -1 < K := by linarith only [hK]
    let X := IntervalGaussian.jetNorm hK' c p
    let Y := IntervalGaussian.sourceNorm hK' c p
    let t : Icc K T := ⟨T,hKT.le,le_rfl⟩
    let ω := (Real.sqrt (R-T)*value φ t)*dp T-
      (Real.sqrt (R-T)*velocity φ t-value φ t/(2*Real.sqrt (R-T)))*d T
    (∀ F, X (Shat F) ≤ L/K*Y F) → (∀ F, X (M F) ≤ L/K*Y F) →
    X φ+X H ≤ ε*(1+K)^(-p) → X ψ+X k ≤ ε*(1+K)^(-p) →
    |ω|/(|d T|+|dp T|/(1+T)) ≤ CE*Real.exp (-cE*T^2) →
    |value H t|+|velocity H t|/(1+T) ≤ CE*Real.exp (-cE*T^2) →
    X (φ-ψ)+X (H-k) ≤
      (3/2:ℝ)*(CE*(2*(1+B)*(1/a+B/a+1)+6))*Real.exp (-(cE/2)*T^2) := by
  intro hK' X Y t ω hSbound hMbound hball hball' hQs hQg
  obtain ⟨PS,hPSval,hPS,hPSleft,hWPS⟩ := ScalarEndpointCorrection.exists_correction_jet
    (ω := ω) hKT hTR hd hdp (fun x hx => (hpos x hx).ne')
  let PG : Jet K T := MagneticEndpointCorrection.jet hTR (value H t) (velocity H t)
  have hPG : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity PG))
      (velocity PG x/(R-x)+value PG x/(R-x)^2) (Icc K T) (x:ℝ) := by
    intro x
    exact (MagneticEndpointCorrection.jet_velocity_equation hTR (value H t) (velocity H t) x).congr_of_mem
      (fun y hy => IccExtend_of_mem hKT.le (velocity PG) hy) x.property
  have hends := MagneticEndpointCorrection.jet_endpoint hKT.le hTR (value H t) (velocity H t)
  have hidentity := physical_corrected_green_identity hKT hTR hd hdp hdK hpos
    v hv S Shat hS hShat M hM G hG φ H ψ k PS PG hφ hψ hH hk hPS hPG
    hleft hPSleft hWPS hWψ hends.1 hends.2 hkT hkpT
  have habs := corrected_pair_norm_bound hK hc hcut (by norm_num : (0:ℝ) ≤ 6)
    hε hβ hL hlarge G hGbound Shat M φ H ψ k PS PG
    hSbound hMbound hball hball' hidentity.1 hidentity.2
  have hs := ScalarEndpointCorrection.jetNorm_bound hK hKT hhalf hR ha hB hc.le hp
    (fun x hx => (hd x hx).continuousWithinAt) hpos hratio hjet PS hPSval
  have hg := MagneticEndpointCorrection.jet_norm_bound hTR hK hKT hhalf
    (by linarith only [hR]) hc.le hp (value H t) (velocity H t)
  have hA : 0 ≤ 2*(1+B)*(1/a+B/a+1) := by positivity
  have hsum := endpoint_correction_sum_le (by linarith only [hR]) hwindow hcE hcweak hlog
    hA hCE hs hg hQs hQg (by linarith only [hK,hKT])
  exact habs.trans (by nlinarith only [hsum])

end GiantVortex.NonlinearLeft
end
