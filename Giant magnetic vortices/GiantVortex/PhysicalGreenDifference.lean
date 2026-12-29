module

public import GiantVortex.PhysicalGreenDifferenceScalar
public import GiantVortex.PhysicalGreenDifferenceMagnetic
public import GiantVortex.NonlinearLeftSourceMaps

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

/-- Endpoint correction followed by unrestricted linear uniqueness gives the
printed finite-interval identity. Here `PS` is the physical-variable correction
`u^(-1/2) P_S` from the manuscript; its displayed trace is the raw conjugated
Wronskian. The source maps retain the uncorrected inputs. -/
theorem physical_corrected_green_identity {K T R N β : ℝ}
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
    (φ H ψ k PS PG : Jet K T)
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
    (hPS : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity PS))
      (velocity PS x/(R-x)+((N/(R-x)-N*(R-x)/R^2)^2-β)*value PS x)
      (Icc K T) (x:ℝ))
    (hPG : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity PG))
      (velocity PG x/(R-x)+value PG x/(R-x)^2) (Icc K T) (x:ℝ))
    (hleft : value φ ⟨K,le_rfl,hKT.le⟩ = value ψ ⟨K,le_rfl,hKT.le⟩)
    (hPSleft : value PS ⟨K,le_rfl,hKT.le⟩ = 0)
    (hWPS : (Real.sqrt (R-T)*value PS ⟨T,hKT.le,le_rfl⟩)*dp T-
        (Real.sqrt (R-T)*velocity PS ⟨T,hKT.le,le_rfl⟩-
          value PS ⟨T,hKT.le,le_rfl⟩/(2*Real.sqrt (R-T)))*d T =
      (Real.sqrt (R-T)*value φ ⟨T,hKT.le,le_rfl⟩)*dp T-
        (Real.sqrt (R-T)*velocity φ ⟨T,hKT.le,le_rfl⟩-
          value φ ⟨T,hKT.le,le_rfl⟩/(2*Real.sqrt (R-T)))*d T)
    (hWψ : (Real.sqrt (R-T)*value ψ ⟨T,hKT.le,le_rfl⟩)*dp T-
        (Real.sqrt (R-T)*velocity ψ ⟨T,hKT.le,le_rfl⟩-
          value ψ ⟨T,hKT.le,le_rfl⟩/(2*Real.sqrt (R-T)))*d T = 0)
    (hPGT : value PG ⟨T,hKT.le,le_rfl⟩ = value H ⟨T,hKT.le,le_rfl⟩)
    (hPGpT : velocity PG ⟨T,hKT.le,le_rfl⟩ = velocity H ⟨T,hKT.le,le_rfl⟩)
    (hkT : value k ⟨T,hKT.le,le_rfl⟩ = 0)
    (hkpT : velocity k ⟨T,hKT.le,le_rfl⟩ = 0) :
    (φ-ψ = PS+Shat (scalarSourceMap β G (value φ) (value H)-
      scalarSourceMap β G (value ψ) (value k))) ∧
    (H-k = PG+M (magneticSourceMap G (value φ) (value H)-
      magneticSourceMap G (value ψ) (value k))) := by
  refine ⟨scalar_corrected_green_identity hKT hTR hd hdp hdK hpos v hv S Shat hS hShat
    _ _ φ ψ PS ?_ ?_ hPS hleft hPSleft hWPS hWψ, ?_⟩
  · intro x
    apply (hφ x).congr_deriv
    rw [scalarSourceMap_apply, ← hG x]
    dsimp only [scalarSource]
    ring
  · intro x
    apply (hψ x).congr_deriv
    rw [scalarSourceMap_apply, ← hG x]
    dsimp only [scalarSource]
    ring
  · exact magnetic_corrected_green_identity hKT hTR M hM _ _ H k PG
      (fun x => by simpa only [magneticSourceMap_apply, magneticSource] using hH x)
      (fun x => by simpa only [magneticSourceMap_apply, magneticSource] using hk x)
      hPG hPGT hPGpT hkT hkpT

end GiantVortex.NonlinearLeft
end
