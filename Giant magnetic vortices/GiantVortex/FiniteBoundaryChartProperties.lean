module

public import GiantVortex.FiniteNonlinearBoundaryCharacterization
public import GiantVortex.FiniteQuantitativeChartRegularity

/-! The full finite nonlinear boundary class and its unrestricted original-ball
uniqueness, retaining any additional property of the same integral chart. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

set_option backward.isDefEq.respectTransparency false in
theorem finite_boundary_chart_properties {K T R N β c p r : ℝ} (ha : -1 < K)
    (hr : 0 ≤ r) (I : Set ℝ)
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
    (Zn : ℝ → WithLp 1 (Jet K T × Jet K T))
    (hZs : ContDiffOn ℝ 1 Zn I)
    (hZ : ∀ C ∈ I,
      IntervalGaussian.jetNorm ha c p (Zn C).fst+IntervalGaussian.jetNorm ha c p (Zn C).snd ≤ r/2 ∧
      ((Zn C).fst = C • v+Shat (scalarSourceMap β G (value (Zn C).fst) (value (Zn C).snd)) ∧
       (Zn C).snd = M (magneticSourceMap G (value (Zn C).fst) (value (Zn C).snd))) ∧
      ∀ z : WithLp 1 (Jet K T × Jet K T),
        IntervalGaussian.jetNorm ha c p z.fst+IntervalGaussian.jetNorm ha c p z.snd ≤ r →
        (z.fst = C • v+Shat (scalarSourceMap β G (value z.fst) (value z.snd)) ∧
         z.snd = M (magneticSourceMap G (value z.fst) (value z.snd))) → z = Zn C)
    (Q : ℝ → (Jet K T × Jet K T) → Prop)
    (hQ : ∀ C ∈ I, Q C ((Zn C).fst,(Zn C).snd)) :
          let Sol := fun C (z : IntervalC1.Jet K T × IntervalC1.Jet K T) =>
            IntervalGaussian.jetNorm ha c p z.1+IntervalGaussian.jetNorm ha c p z.2 ≤ r ∧
            IntervalC1.value z.1 ⟨K,le_rfl,hKT.le⟩ = C ∧
            (∃ v q : ℝ → ℝ,
              (∀ x : Icc K T, v x = IntervalC1.velocity z.1 x ∧
                q x = N/(R-x)^2+N/R^2+IntervalC1.velocity z.2 x) ∧
              ∀ x : Icc K T,
                HasDerivWithinAt v (IntervalC1.velocity z.1 x/(R-x)+
                  (((N/(R-x)-N*(R-x)/R^2)+IntervalC1.value z.2 x)^2-β)*IntervalC1.value z.1 x+
                    β*(IntervalC1.value z.1 x)^3) (Icc K T) (x:ℝ) ∧
                HasDerivWithinAt q ((N/(R-x)^2+N/R^2+IntervalC1.velocity z.2 x)/(R-x)+
                  ((N/(R-x)-N*(R-x)/R^2)+IntervalC1.value z.2 x)/(R-x)^2+
                    2*((N/(R-x)-N*(R-x)/R^2)+IntervalC1.value z.2 x)*(IntervalC1.value z.1 x)^2) (Icc K T) (x:ℝ)) ∧
            (Real.sqrt (R-T)*IntervalC1.value z.1 ⟨T,hKT.le,le_rfl⟩)*dp T-
              (Real.sqrt (R-T)*IntervalC1.velocity z.1 ⟨T,hKT.le,le_rfl⟩-
                IntervalC1.value z.1 ⟨T,hKT.le,le_rfl⟩/(2*Real.sqrt (R-T)))*d T = 0 ∧
            IntervalC1.value z.2 ⟨T,hKT.le,le_rfl⟩ = 0 ∧
            IntervalC1.velocity z.2 ⟨T,hKT.le,le_rfl⟩ = 0
    ∃ Z : ℝ → Jet K T × Jet K T, ContDiffOn ℝ 1 Z I ∧ ∀ C ∈ I,
      IntervalGaussian.jetNorm ha c p (Z C).1+IntervalGaussian.jetNorm ha c p (Z C).2 ≤ r/2 ∧
      Sol C (Z C) ∧ (∀ z, Sol C z → z = Z C) ∧ Q C (Z C) := by
  intro Sol
  let e := WithLp.prodContinuousLinearEquiv 1 ℝ (Jet K T) (Jet K T)
  refine ⟨fun C => e (Zn C),e.contDiff.comp_contDiffOn hZs,?_⟩
  intro C hC
  have hiff := fun φ H => finite_integral_iff_nonlinear_boundary (C := C)
    hKT hTR hd hdp hdK hpos G hG v hv S Shat M hS hShat hM φ H
  refine ⟨(hZ C hC).1,⟨(hZ C hC).1.trans (half_le_self hr),
    (hiff (Zn C).fst (Zn C).snd).mp (hZ C hC).2.1⟩,?_,hQ C hC⟩
  intro z hz
  exact (e.apply_symm_apply z).symm.trans
    (congrArg e ((hZ C hC).2.2 (e.symm z) hz.1 ((hiff z.1 z.2).mpr hz.2)))

end GiantVortex.NonlinearLeft
end
