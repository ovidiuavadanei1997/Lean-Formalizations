module

public import GiantVortex.FiniteScalarBoundaryCharacterization
public import GiantVortex.FiniteMagneticBoundaryCharacterization
public import GiantVortex.NonlinearLeftSourceMaps

/-! The literal finite nonlinear fixed-point equations equal the full translated
ODE class, with its conjugated scalar boundary and both magnetic terminal jets. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

theorem finite_integral_iff_nonlinear_boundary {K T R N β C : ℝ}
    (hKT : K < T) (hTR : T < R) {d dp : ℝ → ℝ}
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp
      (((N/(R-x)-N*(R-x)/R^2)^2-β-1/(4*(R-x)^2))*d x) (Icc K T) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (G : C(Icc K T, ℝ)) (hG : ∀ x, G x = N/(R-x)-N*(R-x)/R^2)
    (v : Jet K T) (hv : ∀ x : Icc K T, value v x = Real.sqrt (R-K)/Real.sqrt (R-x)*d x)
    (S Shat M : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x)
    (hShat : ∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
      (∀ x, Fhalf x = (R-x)^(1/2:ℝ)*F x) ∧
      ∀ x, value (Shat F) x = (R-x)^(-1/2:ℝ)*value (S Fhalf) x)
    (hM : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (M F) x = ∫ s in (x:ℝ)..T, ((s-x)-(s-x)^2/(2*(R-x)))*IccExtend hKT.le F s)
    (φ H : Jet K T) :
    let G₀ := fun x => N/(R-x)-N*(R-x)/R^2
    let G₀p := fun x => N/(R-x)^2+N/R^2
    (φ = C • v+Shat (scalarSourceMap β G (value φ) (value H)) ∧
      H = M (magneticSourceMap G (value φ) (value H))) ↔
    (value φ ⟨K,le_rfl,hKT.le⟩ = C ∧
      (∃ q t : ℝ → ℝ,
        (∀ x : Icc K T, q x = velocity φ x ∧ t x = G₀p x+velocity H x) ∧
        ∀ x : Icc K T,
          HasDerivWithinAt q (velocity φ x/(R-x)+((G₀ x+value H x)^2-β)*value φ x+
            β*(value φ x)^3) (Icc K T) (x:ℝ) ∧
          HasDerivWithinAt t ((G₀p x+velocity H x)/(R-x)+(G₀ x+value H x)/(R-x)^2+
            2*(G₀ x+value H x)*(value φ x)^2) (Icc K T) (x:ℝ)) ∧
      (Real.sqrt (R-T)*value φ ⟨T,hKT.le,le_rfl⟩)*dp T-
        (Real.sqrt (R-T)*velocity φ ⟨T,hKT.le,le_rfl⟩-
          value φ ⟨T,hKT.le,le_rfl⟩/(2*Real.sqrt (R-T)))*d T = 0 ∧
      value H ⟨T,hKT.le,le_rfl⟩ = 0 ∧ velocity H ⟨T,hKT.le,le_rfl⟩ = 0) := by
  intro G₀ G₀p
  let Fs := scalarSourceMap β G (value φ) (value H)
  let Fm := magneticSourceMap G (value φ) (value H)
  obtain ⟨Fhalf, hhalf, hShatF⟩ := hShat Fs
  have hhalf' : ∀ x, Fhalf x = Real.sqrt (R-x)*Fs x := fun x =>
    (hhalf x).trans (by rw [Real.sqrt_eq_rpow])
  have hShatF' : ∀ x, value (Shat Fs) x = value (S Fhalf) x/Real.sqrt (R-x) := fun x => by
    rw [hShatF x, neg_div, Real.rpow_neg (sub_nonneg.mpr (x.property.2.trans hTR.le)),
      ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm]
  have hs := conjugated_response_iff_boundary (C := C) hKT hTR hd hdp hdK hpos v hv
    S Shat hS Fs Fhalf hhalf' hShatF' φ
  have hm := magnetic_response_iff_boundary (N := N) hKT hTR M hM Fm H
  have hscalar : ∀ x : Icc K T,
      velocity φ x/(R-x)+(G₀ x^2-β)*value φ x+Fs x =
        velocity φ x/(R-x)+((G₀ x+value H x)^2-β)*value φ x+β*(value φ x)^3 := by
    intro x
    dsimp only [Fs]
    rw [scalarSourceMap_apply, hG]
    dsimp only [scalarSource, G₀]
    ring
  have hmagnetic : ∀ x : Icc K T, Fm x = 2*(G₀ x+value H x)*(value φ x)^2 := fun x => by
    dsimp only [Fm]
    rw [magneticSourceMap_apply, hG]
    rfl
  constructor
  · rintro ⟨hφ, hH⟩
    obtain ⟨hleft, ⟨q, hq, hdq⟩, hW⟩ := hs.mp hφ
    obtain ⟨⟨t, ht, hdt⟩, hzero, hpzero⟩ := hm.mp hH
    exact ⟨hleft, ⟨q, t, fun x => ⟨hq x, ht x⟩, fun x =>
      ⟨(hdq x).congr_deriv (hscalar x), (hdt x).congr_deriv
        (congrArg (fun a:ℝ => (G₀p x+velocity H x)/(R-x)+(G₀ x+value H x)/(R-x)^2+a)
          (hmagnetic x))⟩⟩, hW, hzero, hpzero⟩
  · rintro ⟨hleft, ⟨q, t, hqt, hdqt⟩, hW, hzero, hpzero⟩
    exact ⟨hs.mpr ⟨hleft, ⟨q, fun x => (hqt x).1,
      fun x => ((hdqt x).1).congr_deriv (hscalar x).symm⟩, hW⟩,
      hm.mpr ⟨⟨t, fun x => (hqt x).2, fun x => ((hdqt x).2).congr_deriv
        (congrArg (fun a:ℝ => (G₀p x+velocity H x)/(R-x)+(G₀ x+value H x)/(R-x)^2+a)
          (hmagnetic x).symm)⟩, hzero, hpzero⟩⟩

end GiantVortex.NonlinearLeft
end
