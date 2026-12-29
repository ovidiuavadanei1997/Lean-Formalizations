module

public import GiantVortex.IntervalJetConjugation
public import GiantVortex.ScalarConjugationKernelIntegral
import Mathlib.Tactic.Ring

/-! The exact kernels of the scalar conjugation and its difference from the
unconjugated inverse, with integrability for every continuous source. -/

public section
open Set MeasureTheory
namespace GiantVortex.IntervalC1

theorem exists_conjugation_of_kernel {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T) (G H : Icc K T → ℝ → ℝ)
    (hrep : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      IntervalIntegrable (fun s => G x s * IccExtend hKT.le F s) volume K T ∧
      IntervalIntegrable (fun s => H x s * IccExtend hKT.le F s) volume K T ∧
      value (S F) x = ∫ s in K..T, G x s * IccExtend hKT.le F s ∧
      velocity (S F) x = ∫ s in K..T, H x s * IccExtend hKT.le F s) :
    ∃ Shat : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
      (∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
        (∀ x : Icc K T, Fhalf x = (R-x) ^ (1/2 : ℝ) * F x) ∧
        (∀ x : Icc K T, value (Shat F) x = (R-x) ^ (-1/2 : ℝ) * value (S Fhalf) x)) ∧
      ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
        let a := (Real.sqrt (R-x))⁻¹
        let ap := a/(2*(R-x))
        let b := fun s : ℝ => Real.sqrt (R-s)
        let Ghat := fun s => a*b s*G x s
        let Hhat := fun s => (ap*b s*G x s+a*b s*H x s)/(1+(x : ℝ))
        let Hnorm := fun s => H x s/(1+(x : ℝ))
        let F0 := IccExtend hKT.le F
        IntervalIntegrable (fun s => Ghat s*F0 s) volume K T ∧
        IntervalIntegrable (fun s => Hhat s*F0 s) volume K T ∧
        value (Shat F) x = ∫ s in K..T, Ghat s*F0 s ∧
        velocity (Shat F) x/(1+(x : ℝ)) = ∫ s in K..T, Hhat s*F0 s ∧
        IntervalIntegrable (fun s => (Ghat s-G x s)*F0 s) volume K T ∧
        IntervalIntegrable (fun s => (Hhat s-Hnorm s)*F0 s) volume K T ∧
        value (Shat F-S F) x = ∫ s in K..T, (Ghat s-G x s)*F0 s ∧
        velocity (Shat F-S F) x/(1+(x : ℝ)) = ∫ s in K..T, (Hhat s-Hnorm s)*F0 s :=
  (exists_sqrt_conjugation hKT hTR S).imp (fun Shat hShat =>
    have hchar : ∀ F : C(Icc K T, ℝ), ∃ Fb : C(Icc K T, ℝ),
        (∀ x : Icc K T, Fb x = (R-x)^(1/2 : ℝ)*F x) ∧
        (∀ x : Icc K T, value (Shat F) x = (R-x)^(-1/2 : ℝ)*value (S Fb) x) :=
      fun F => (hShat F).imp (fun Fb hFb => ⟨
        fun x => (hFb.1 x).trans (congrArg (fun z => z * F x) (Real.sqrt_eq_rpow (R-x))),
        fun x => (hFb.2.1 x).trans (congrArg (fun z => z * value (S Fb) x) (by
          rw [neg_div, Real.rpow_neg (sub_pos.mpr (x.property.2.trans_lt hTR)).le,
            ← Real.sqrt_eq_rpow]))⟩)
    ⟨hchar, fun F x =>
      let a := (Real.sqrt (R-x))⁻¹
      let ap := a/(2*(R-x))
      let b := fun s : ℝ => Real.sqrt (R-s)
      let w := 1+(x : ℝ)
      let Ghat := fun s => a*b s*G x s
      let Hhat := fun s => (ap*b s*G x s+a*b s*H x s)/w
      let Hnorm := fun s => H x s/w
      let F0 := IccExtend hKT.le F
      (hShat F).elim (fun Fb hFb =>
        have hFb0 : ∀ s ∈ Icc K T, IccExtend hKT.le Fb s = b s * F0 s :=
          fun s hs => (IccExtend_of_mem hKT.le Fb hs).trans
            ((hFb.1 ⟨s, hs⟩).trans (congrArg (fun z => b s*z)
              (IccExtend_of_mem hKT.le F hs).symm))
        have hSb := hrep Fb x
        have hS0 := hrep F x
        have hGhat := ScalarConjugationKernelIntegral.multiply_source (a := a) hKT.le hFb0 hSb.1
        have hHhat := ScalarConjugationKernelIntegral.differentiated_multiply_source
          (a := a) (ap := ap) (w := w) hKT.le hFb0 hSb.1 hSb.2.1
        have hHnorm := ScalarConjugationKernelIntegral.divide_source (w := w) hS0.2.1
        have hGdiff := ScalarConjugationKernelIntegral.subtract_source hGhat.1 hS0.1
        have hHdiff := ScalarConjugationKernelIntegral.subtract_source hHhat.1 hHnorm.1
        have hv : value (Shat F) x = ∫ s in K..T, Ghat s*F0 s :=
          (hFb.2.1 x).trans ((congrArg (fun z => a*z) hSb.2.2.1).trans hGhat.2.symm)
        have hd : velocity (Shat F) x/w = ∫ s in K..T, Hhat s*F0 s :=
          (congrArg (fun z => z/w) (hFb.2.2 x)).trans
            ((congrArg₂ (fun u v => (ap*u+a*v)/w) hSb.2.2.1 hSb.2.2.2).trans hHhat.2.symm)
        have hd0 : velocity (S F) x/w = ∫ s in K..T, Hnorm s*F0 s :=
          (congrArg (fun z => z/w) hS0.2.2.2).trans hHnorm.2.symm
        ⟨hGhat.1, hHhat.1, hv, hd, hGdiff.1, hHdiff.1,
          (congrArg₂ (fun u v => u-v) hv hS0.2.2.1).trans hGdiff.2.symm,
          (show velocity (Shat F-S F) x/w = velocity (Shat F) x/w-velocity (S F) x/w from by
            change (velocity (Shat F) x-velocity (S F) x)/w = _
            ring).trans ((congrArg₂ (fun u v => u-v) hd hd0).trans hHdiff.2.symm)⟩)⟩)

end GiantVortex.IntervalC1
end
