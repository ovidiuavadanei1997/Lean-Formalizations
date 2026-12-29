module

public import GiantVortex.FiniteNonlinearBallInvariance
public import GiantVortex.TruncatedNonlinearFixedPoint
public import GiantVortex.FiniteComparisonNormContraction
public import GiantVortex.HalfLineComparisonNormContraction
public import GiantVortex.ActualCommonScalarFrames
public import GiantVortex.FiniteGaussianHomogeneous
public import GiantVortex.NonlinearLeftPhaseCutoff
public import GiantVortex.NonlinearLeftBallBounds
public import GiantVortex.HalfLineNonlinearContraction
public import GiantVortex.FiniteNonlinearLeftContraction
public import GiantVortex.NonlinearLeftRadius
public import GiantVortex.ContinuousIntervalMagneticWeightedBound
public import GiantVortex.RadialUniformMagneticSlope
public import GiantVortex.EmptyCoreHalfWindowBounds

/-! Original-ball fixed points for the truncated limiting map, retaining the
same common weights, frames and all finite/half-line contraction estimates. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

theorem exists_actual_common_truncated_fixedPoints (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) {p : ℝ} (hp : 0 ≤ p) :
    ∃ c Clog₀ L Bframe : ℝ, 0 < c ∧ (∀ β ∈ J, c < Real.sqrt (β:ℝ)/2) ∧ 0 < Clog₀ ∧ 0 < L ∧ 0 ≤ Bframe ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀,
      ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      let ha : -1 < K := by linarith only [hK₀, hK]
      let w := HalfLineGaussian.weight ha c p
      let dw := HalfLineGaussian.derivativeWeight ha c p
      let E := HalfLineC1.Jet K w dw
      let r := ε*(1+K)^(-p)
      let Eq := HalfLineC1.Jet K (HalfLineGaussian.weight ha c (p+2))
        (HalfLineGaussian.derivativeWeight ha c (p+2))
      p+2 ≤ c/2*K^2 ∧ ∃ I : E →ₗ[ℝ] Eq,
        (∀ z x, HalfLineC1.value (I z) x = HalfLineC1.value z x ∧
          HalfLineC1.velocity (I z) x = HalfLineC1.velocity z x) ∧
        (∀ z, ‖I z‖ ≤ (1+K)^(p-(p+2))*‖z‖) ∧ ∀ Clog : ℝ, Clog₀ ≤ Clog → ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
      let Glim : C(Ici K, ℝ) := ⟨fun x => Real.sqrt (β : ℝ)*(x : ℝ),
        continuous_const.mul continuous_subtype_val⟩
      let Fs := fun φ h : E => HalfLineC1.extend
        (scalarSourceMap β Glim (HalfLineC1.value φ) (HalfLineC1.value h))
      let Fm := fun φ h : E => HalfLineC1.extend
        (magneticSourceMap Glim (HalfLineC1.value φ) (HalfLineC1.value h))
      ∃ dm dmp : ℝ → ℝ, dm K = 1 ∧ Tendsto dm atTop (𝓝 0) ∧
        (∀ x ∈ Ici K, 0 < dm x ∧ HasDerivAt dm (dmp x) x ∧
          HasDerivAt dmp (((β : ℝ)*x^2-β)*dm x) x) ∧
        (∀ x ∈ Ici K, |dmp x| ≤ Bframe*(1+x)*dm x) ∧
        (∀ x ∈ Ici K, ∀ s ∈ Ici x, dm s/dm x ≤ Real.exp (-(2*c)*(s^2-x^2))) ∧
        (∀ φ h : E, ∃! z : E × E, ∀ x : Ici K,
          HalfLineC1.value z.1 x = ScalarHalfLine.response dm (companion dm K) (Fs φ h) K x ∧
          HalfLineC1.value z.2 x = ∫ s in Ici (x : ℝ), (s-x)*Fm φ h s) ∧
        (∀ v φ h ψ k : E, ∀ z u : E × E, ‖φ‖+‖h‖ ≤ r → ‖ψ‖+‖k‖ ≤ r →
          (∀ x : Ici K, HalfLineC1.value z.1 x = ScalarHalfLine.response dm (companion dm K) (Fs φ h) K x ∧
            HalfLineC1.value z.2 x = ∫ s in Ici (x : ℝ), (s-x)*Fm φ h s) →
          (∀ x : Ici K, HalfLineC1.value u.1 x = ScalarHalfLine.response dm (companion dm K) (Fs ψ k) K x ∧
            HalfLineC1.value u.2 x = ∫ s in Ici (x : ℝ), (s-x)*Fm ψ k s) →
          ‖(v+z.1)-(v+u.1)‖+‖z.2-u.2‖ ≤ (1/3 : ℝ)*(‖φ-ψ‖+‖h-k‖)) ∧
        (∀ v φ h ψ k : E, ∀ z u : E × E, ‖φ‖+‖h‖ ≤ r → ‖ψ‖+‖k‖ ≤ r →
          (∀ x : Ici K, HalfLineC1.value z.1 x = ScalarHalfLine.response dm (companion dm K) (Fs φ h) K x ∧
            HalfLineC1.value z.2 x = ∫ s in Ici (x : ℝ), (s-x)*Fm φ h s) →
          (∀ x : Ici K, HalfLineC1.value u.1 x = ScalarHalfLine.response dm (companion dm K) (Fs ψ k) K x ∧
            HalfLineC1.value u.2 x = ∫ s in Ici (x : ℝ), (s-x)*Fm ψ k s) →
          ‖I ((v+z.1)-(v+u.1))‖+‖I (z.2-u.2)‖ ≤ (1/3 : ℝ)*(‖I (φ-ψ)‖+‖I (h-k)‖)) ∧
        (∃ v : E, (∀ x : Ici K, HalfLineC1.value v x = dm x) ∧
          ∀ C : ℝ, |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2 →
          ∀ φ h : E, ∀ z : E × E, ‖φ‖+‖h‖ ≤ r →
          (∀ x : Ici K, HalfLineC1.value z.1 x = ScalarHalfLine.response dm (companion dm K) (Fs φ h) K x ∧
            HalfLineC1.value z.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm φ h s) →
          ‖C • v+z.1‖+‖z.2‖ ≤ r) ∧
        ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
        ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let Λ := Clog*Real.sqrt (Real.log R)
        let Γ₀ : ℝ → ℝ := fun x => (n : ℝ)/(R-x)-n*(R-x)/R^2
        let V₀ : ℝ → ℝ := fun x => (Γ₀ x)^2-(β : ℝ)-1/(4*(R-x)^2)
        ∃ hKL : K < Λ, ∃ hLR : Λ < R, ∃ D Dp : C(Ico K R, ℝ), ∃ d dp : ℝ → ℝ,
          D ⟨K, le_rfl, hKL.trans hLR⟩ = 1 ∧
          (∀ x : Ico K R, d x = D x ∧ dp x = Dp x) ∧
          (∀ x : Ico K R, 0 < D x ∧
            HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
            HasDerivWithinAt dp (V₀ x*D x) (Ico K R) (x : ℝ)) ∧
          (∃ a : ℝ, 0 < a ∧ Tendsto
            (fun x : Ico K R => D x/(R-x)^((n : ℝ)+1/2))
            (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
          ∃ G : C(Icc K Λ, ℝ), (∀ x, G x = Γ₀ x) ∧
          ∃ S Shat M : C(Icc K Λ, ℝ) →ₗ[ℝ] IntervalC1.Jet K Λ,
            (∀ F x, IntervalC1.value (S F) x =
              ScalarMixedGreenCalculus.response d (companion d K) (IccExtend hKL.le F) K Λ x) ∧
            (∀ F, ∃ Fhalf : C(Icc K Λ, ℝ), (∀ x, Fhalf x = (R-x)^(1/2 : ℝ)*F x) ∧
              ∀ x, IntervalC1.value (Shat F) x = (R-x)^(-1/2 : ℝ)*IntervalC1.value (S Fhalf) x) ∧
            (∀ F x, IntervalC1.value (M F) x = ∫ s in (x : ℝ)..Λ,
              ((s-x)-(s-x)^2/(2*(R-x)))*IccExtend hKL.le F s) ∧
            ∃ Sm Mm : C(Icc K Λ, ℝ) →ₗ[ℝ] IntervalC1.Jet K Λ,
            (∀ F x, IntervalC1.value (Sm F) x =
              ScalarMixedGreenCalculus.response dm (companion dm K) (IccExtend hKL.le F) K Λ x) ∧
            (∀ F x, IntervalC1.value (Mm F) x = ∫ s in (x:ℝ)..Λ, (s-x)*IccExtend hKL.le F s) ∧
            (let Gm : C(Icc K Λ, ℝ) := ⟨fun x => Real.sqrt (β:ℝ)*(x:ℝ),
               continuous_const.mul continuous_subtype_val⟩
             ∀ q : ℝ, q=p ∨ q=p+2 →
             let X := IntervalGaussian.jetNorm ha c p
             let Xq := IntervalGaussian.jetNorm ha c q
             let Yq := IntervalGaussian.sourceNorm ha c q
             (∀ F, Xq (Sm F) ≤ L/K*Yq F ∧ Xq (Mm F) ≤ L/K*Yq F) ∧
             ∀ v φ h ψ k : IntervalC1.Jet K Λ, X φ+X h ≤ r → X ψ+X k ≤ r →
               Xq ((v+Sm (scalarSourceMap β Gm (IntervalC1.value φ) (IntervalC1.value h)))-
                 (v+Sm (scalarSourceMap β Gm (IntervalC1.value ψ) (IntervalC1.value k)))) +
               Xq (Mm (magneticSourceMap Gm (IntervalC1.value φ) (IntervalC1.value h))-
                 Mm (magneticSourceMap Gm (IntervalC1.value ψ) (IntervalC1.value k))) ≤
               (1/3 : ℝ)*(Xq (φ-ψ)+Xq (h-k))) ∧
            (∃ vm : IntervalC1.Jet K Λ,
              (∀ x : Icc K Λ, IntervalC1.value vm x = dm x ∧ IntervalC1.velocity vm x = dmp x) ∧
              ∀ C : ℝ, |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2 →
              let Gm : C(Icc K Λ, ℝ) := ⟨fun x => Real.sqrt (β:ℝ)*(x:ℝ),
                continuous_const.mul continuous_subtype_val⟩
              let X := IntervalGaussian.jetNorm ha c p
              (∀ φ h : IntervalC1.Jet K Λ, X φ+X h ≤ r →
                X (C • vm+Sm (scalarSourceMap β Gm (IntervalC1.value φ) (IntervalC1.value h)))+
                  X (Mm (magneticSourceMap Gm (IntervalC1.value φ) (IntervalC1.value h))) ≤ r) ∧
              ∃! z : IntervalC1.Jet K Λ × IntervalC1.Jet K Λ,
                X z.1+X z.2 ≤ r ∧
                z.1 = C • vm+Sm (scalarSourceMap β Gm (IntervalC1.value z.1) (IntervalC1.value z.2)) ∧
                z.2 = Mm (magneticSourceMap Gm (IntervalC1.value z.1) (IntervalC1.value z.2))) ∧
            (let X := IntervalGaussian.jetNorm ha c p
             let Xq := IntervalGaussian.jetNorm ha c (p+2)
             let Yq := IntervalGaussian.sourceNorm ha c (p+2)
             (∀ F, Xq (Shat F) ≤ L/K*Yq F ∧ Xq (M F) ≤ L/K*Yq F) ∧
             ∀ v φ h ψ k : IntervalC1.Jet K Λ, X φ+X h ≤ r → X ψ+X k ≤ r →
               Xq ((v+Shat (scalarSourceMap β G (IntervalC1.value φ) (IntervalC1.value h)))-
                 (v+Shat (scalarSourceMap β G (IntervalC1.value ψ) (IntervalC1.value k)))) +
               Xq (M (magneticSourceMap G (IntervalC1.value φ) (IntervalC1.value h))-
                 M (magneticSourceMap G (IntervalC1.value ψ) (IntervalC1.value k))) ≤
               (1/3 : ℝ)*(Xq (φ-ψ)+Xq (h-k))) ∧
            (let X := IntervalGaussian.jetNorm ha c p
             let Y := IntervalGaussian.sourceNorm ha c p
             (∀ F, X (Shat F) ≤ L/K*Y F ∧ X (M F) ≤ L/K*Y F) ∧
             (∃ v : IntervalC1.Jet K Λ,
               (∀ x, IntervalC1.value v x = Real.sqrt (R-K)/Real.sqrt (R-x)*d x) ∧
               ∀ C : ℝ, |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2 →
               ∀ φ h : IntervalC1.Jet K Λ, X φ+X h ≤ r →
               X (C • v+Shat (scalarSourceMap β G (IntervalC1.value φ) (IntervalC1.value h))) +
                 X (M (magneticSourceMap G (IntervalC1.value φ) (IntervalC1.value h))) ≤ r) ∧
             ∀ v φ h ψ k : IntervalC1.Jet K Λ, X φ+X h ≤ r → X ψ+X k ≤ r →
               X ((v+Shat (scalarSourceMap β G (IntervalC1.value φ) (IntervalC1.value h)))-
                 (v+Shat (scalarSourceMap β G (IntervalC1.value ψ) (IntervalC1.value k)))) +
               X (M (magneticSourceMap G (IntervalC1.value φ) (IntervalC1.value h))-
                 M (magneticSourceMap G (IntervalC1.value ψ) (IntervalC1.value k))) ≤
               (1/3 : ℝ)*(X (φ-ψ)+X (h-k))) := by
  obtain ⟨c, hc, hcβ, Kbase, hKbase, Clog₀, hClog₀, Cs, B, hCs, hB, hfamily⟩ :=
    ActualCommonScalarFrames.exists_uniform_estimates J hJ hJo p hp
  let L := max Cs (max (8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c) (8/c^2+2/c))
  refine ⟨c, Clog₀, L, B, hc, hcβ, hClog₀, hCs.trans_le (le_max_left _ _), hB.le, fun ε hε => ?_⟩
  obtain ⟨Kphase, _hKphase, hphase⟩ := exists_phase_cutoff J hJ
    (show 0 ≤ 4+2*B by linarith only [hB]) hε
  let Kbase' := max Kbase Kphase
  have hKbase' : 4 ≤ Kbase' := hKbase.trans (le_max_left _ _)
  refine ⟨max Kbase'  (max (Real.sqrt (2*(p+2)/c)) (3*(6*L*6*ε+21*L*ε^2))),
    (by linarith only [hKbase', le_max_left Kbase' (max (Real.sqrt (2*(p+2)/c)) (3*(6*L*6*ε+21*L*ε^2)))]), ?_⟩
  intro K hK ha w dw E r Eq
  have hK1 : 1 ≤ K := (by linarith only [hKbase'] : 1 ≤ Kbase').trans ((le_max_left _ _).trans hK)
  have hcutq : p+2 ≤ c/2*K^2 := by
    have hsqrt : Real.sqrt (2*(p+2)/c) ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
    nlinarith only [(div_le_iff₀ hc).mp (Real.sqrt_le_iff.mp hsqrt).2]
  have hcut : p ≤ c/2*K^2 := (by linarith : p ≤ p+2).trans hcutq
  have hsmall : 6*L*6*(1+K)^p*r/K+21*L*((1+K)^p)^2*r^2/K^2 ≤ 1/3 :=
    (radius_coefficient hK1).trans_le (contraction_coefficient_le_third hK1
      (hCs.le.trans (le_max_left _ _)) (((le_max_right _ _).trans (le_max_right _ _)).trans hK))
  obtain ⟨I, hI, _hIunique⟩ := HalfLineGaussian.existsUnique_exponent_inclusion ha c
    (show p ≤ p+2 by linarith)
  refine ⟨hcutq, I, hI.1, hI.2, fun Clog hClog => ?_⟩
  obtain ⟨_Ccmp, _hCcmp, Nf, hNf, hf⟩ := hfamily K ((le_max_left Kbase Kphase).trans ((le_max_left _ _).trans hK)) Clog hClog
  obtain ⟨Ns, _hNs, hslope⟩ := RadialCompactness.exists_uniform_magnetic_slope_cutoff J hJ 1 zero_lt_one
  refine ⟨max Nf Ns, hNf.trans (le_max_left _ _), fun β hβ => ?_⟩
  intro Glim Fs Fm
  obtain ⟨dm, dmp, hdmK, hdmlim, hmodel, hjet, hratio, Bmodel, hBvalues, _hBchar, hradial⟩ := hf β hβ
  have hparam : |(β : ℝ)| ≤ 4 ∧ Real.sqrt (β : ℝ) ≤ 2 :=
    ⟨(abs_of_pos β.property.1).trans_le β.property.2.le,
      Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa only [show (2 : ℝ)^2=4 by norm_num] using β.property.2.le⟩⟩
  have hGlim : ∀ x : Ici K, |Glim x| ≤ 6*(1+(x : ℝ)) := fun x => by
    have hx : 0 ≤ (x : ℝ) := (zero_le_one.trans hK1).trans x.property
    exact (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx)).trans_le
      ((mul_le_mul_of_nonneg_right hparam.2 hx).trans (by linarith only [hx]))
  have hratio2 : ∀ x ∈ Ici K, ∀ s ∈ Ici x,
      dm s/dm x ≤ Real.exp (-(2*c)*(s^2-x^2)) := fun x hx s hs =>
    (hratio x hx s hs).trans (ScalarMixedGaussianWeightedBound.exp_rate_mono
      (by linarith only [hc] : 2*c ≤ 4*c) ((zero_le_one.trans hK1).trans hx) hs)
  have hgauss : ∀ x ∈ Ici K, |dm x| ≤ Real.exp (-c*(x^2-K^2)) := fun x hx =>
    (abs_of_pos (hmodel x hx).1).trans_le ((show dm x ≤ Real.exp (-(4*c)*(x^2-K^2)) from by
      simpa only [hdmK, div_one] using hratio K le_rfl x hx).trans
      (ScalarMixedGaussianWeightedBound.exp_rate_mono
        (by linarith only [hc] : c ≤ 4*c) (zero_le_one.trans hK1) hx))
  have hhalfLip : ∀ v φ h ψ k : E, ∀ z u : E × E, ‖φ‖+‖h‖ ≤ r → ‖ψ‖+‖k‖ ≤ r →
    (∀ x : Ici K, HalfLineC1.value z.1 x = ScalarHalfLine.response dm (companion dm K) (Fs φ h) K x ∧
      HalfLineC1.value z.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm φ h s) →
    (∀ x : Ici K, HalfLineC1.value u.1 x = ScalarHalfLine.response dm (companion dm K) (Fs ψ k) K x ∧
      HalfLineC1.value u.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm ψ k s) →
    ‖(v+z.1)-(v+u.1)‖+‖z.2-u.2‖ ≤ (1/3:ℝ)*(‖φ-ψ‖+‖h-k‖) :=
    fun v φ h ψ k z u hball hball' hz hu =>
      (halfLine_map_sub_bound (L := L) hK1 hc hp hcut hB.le (by norm_num) hparam.1
        (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
        (fun x hx => (hmodel x hx).2.2.hasDerivWithinAt) hdmK
        (fun x hx => (hmodel x hx).1) hratio2 hjet (by dsimp only [r]; positivity)
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) Glim hGlim
        v φ h ψ k z u hball hball' hz hu).trans
          (mul_le_mul_of_nonneg_right hsmall (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine ⟨dm, dmp, hdmK, hdmlim, hmodel, hjet, hratio2,
    existsUnique_halfLine_response hK1 hc hp hcut hB.le (by norm_num) hparam.1
      (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
      (fun x hx => (hmodel x hx).2.2.hasDerivWithinAt) hdmK
      (fun x hx => (hmodel x hx).1) hratio2 hjet Glim hGlim, ?_, ?_, ?_, ?_⟩
  · exact hhalfLip
  · exact halfLine_comparison_contraction hK1 hc (by linarith only [hp]) hcutq hB.le
      (by norm_num) hparam.1
      (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
      (fun x hx => (hmodel x hx).2.2.hasDerivWithinAt) hdmK
      (fun x hx => (hmodel x hx).1) hratio2 hjet hε.le
      (hCs.le.trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
      (((le_max_right _ _).trans (le_max_right _ _)).trans hK)
      Glim hGlim I (fun z => ContinuousMap.ext (fun x => (hI.1 z x).1)) hI.2
  · obtain ⟨v, hv, hvnorm⟩ := exists_halfLine_homogeneous hK1 hp hB.le
      (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
      (fun x hx => (hmodel x hx).2.2.continuousAt.continuousWithinAt) hgauss
      (fun x hx => (hjet x hx).trans_eq (by rw [abs_of_pos (hmodel x hx).1]))
    refine ⟨v, fun x => (hv x).1, fun C hC φ h z hball hz => ?_⟩
    have hvC : ‖C • v‖ ≤ r/3 := calc
      ‖C • v‖ = |C| * ‖v‖ := halfLine_norm_smul C v
      _ ≤ |C| * ((4+2*B)*(1+K)^(-p)) := mul_le_mul_of_nonneg_left
        (hvnorm.trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity))) (abs_nonneg C)
      _ = (|C| * (4+2*B))*(1+K)^(-p) := by ring
      _ ≤ (ε/3)*(1+K)^(-p) := mul_le_mul_of_nonneg_right
        (hphase K ((le_max_right Kbase Kphase).trans ((le_max_left _ _).trans hK)) β hβ C hC) (by positivity)
      _ = r/3 := by dsimp only [r]; ring
    have hresponse := hhalfLip 0 φ h 0 0 z (0,0) hball
      ((congrArg₂ (fun a b:ℝ => a+b) (show ‖(0:E)‖=0 from norm_zero)
        (show ‖(0:E)‖=0 from norm_zero)).trans_le
          ((zero_add (0:ℝ)).trans_le (mul_nonneg hε.le (by positivity))))
      hz (fun x => halfLine_zero_response β Glim dm (companion dm K) x)
    simp only [zero_add, sub_zero] at hresponse
    exact sum_ball_bound norm norm_add_le (mul_nonneg hε.le (by positivity)) hvC
      (hresponse.trans ((mul_le_mul_of_nonneg_left hball (by norm_num)).trans_eq (by ring)))
  · intro n hn U hU hmin R Λ Γ₀ V₀
    obtain ⟨hKL, hwindow, hKR, D, Dp, d, dp, hDK, hvalues, hpositive, hjets, hFrob, hregularjet, hregularratio, hfinite⟩ :=
      hradial n ((le_max_left _ _).trans hn) U hU hmin
    have hgeometry : Λ < R ∧ 2 ≤ R := by
      constructor <;> linarith only [hKL, hwindow, hK1]
    have hq : (n : ℝ)/R^2 ≤ 2 := by
      have hs := (abs_lt.mp (hslope ⟨β, hβ⟩ n ((le_max_right _ _).trans hn) U hU hmin)).2
      linarith only [show 2*((n : ℝ)/R^2)-Real.sqrt (β : ℝ)<1 from
        by simpa only [mul_div_assoc] using hs, hparam.2]
    let G : C(Icc K Λ, ℝ) := ⟨fun x => Γ₀ x,
      continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn Γ₀ (Icc K Λ) from
        fun x hx => (EmptyCore.gauge_hasDerivAt (n : ℝ) R x
          (sub_pos.mpr (hx.2.trans_lt hgeometry.1)).ne').continuousAt.continuousWithinAt)⟩
    have hG : ∀ x : Icc K Λ, |G x| ≤ 6*(1+(x : ℝ)) := fun x => by
      obtain ⟨hg0, hg⟩ := EmptyCore.half_window_gauge_bounds (Nat.cast_nonneg n) hgeometry.2
        ((zero_le_one.trans hK1).trans x.property.1)
        (by linarith only [x.property.2, hwindow, hK1, hKL]) hq
      exact (abs_of_nonneg hg0).trans_le (hg.trans (by linarith))
    obtain ⟨S, Shat, hS, _hSchar, hShat, hsame, _hcomparison⟩ := hfinite Λ hKL le_rfl
    let M := ContinuousIntervalGaugeResponse.linearMap hKL hgeometry.1
    let Mmodel := ContinuousIntervalMagneticLimit.linearMap hKL
    refine ⟨hKL, hgeometry.1, D, Dp, d, dp, hDK, hvalues,
      fun x => ⟨hpositive x, (hjets x).1, (hjets x).2⟩, hFrob, G, fun _ => rfl,
      S, Shat, M, hS, hShat, ContinuousIntervalGaugeResponse.value_linearMap hKL hgeometry.1,
      Bmodel Λ hKL, Mmodel, hBvalues Λ hKL, ContinuousIntervalMagneticLimit.value_linearMap hKL, ?_, ?_, ?_, ?_⟩
    · intro Gm q hq X Xq Yq
      have hqbounds : p ≤ q ∧ q ≤ c/2*K^2 :=
        hq.elim (fun h => h.symm ▸ ⟨le_rfl, hcut⟩)
          (fun h => h.symm ▸ ⟨by linarith, hcutq⟩)
      have hXYq : (∀ z, 0 ≤ Xq z) ∧ (∀ F, 0 ≤ Yq F) :=
        ⟨fun z => IntervalC1.jetNorm_nonneg _ _ _ _ z, fun F => IntervalC1.sourceNorm_nonneg _ _ F⟩
      have hSmQ : ∀ F, Xq (Bmodel Λ hKL F) ≤ L/K*Yq F := fun F =>
        (show Xq (Bmodel Λ hKL F) ≤ Cs/K*Yq F from by
          linarith only [hsame q hq F, hXYq.1 (S F), hXYq.1 (Shat F)]).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _)
            (zero_le_one.trans hK1)) (hXYq.2 F))
      have hMmQ : ∀ F, Xq (Mmodel F) ≤ L/K*Yq F := fun F =>
        (MagneticWeighted.limit_jetNorm_le hKL hK1 hc hqbounds.2 F).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hK1)) (hXYq.2 F))
      exact ⟨fun F => ⟨hSmQ F, hMmQ F⟩,
        finite_comparison_contraction hK1 hc hqbounds.1
          (hqbounds.2.trans (by nlinarith only [mul_nonneg hc.le (sq_nonneg K)]))
          (by norm_num) hε.le hparam.1 (hCs.le.trans (le_max_left _ _))
          (((le_max_right _ _).trans (le_max_right _ _)).trans hK)
          Gm (fun x => hGlim ⟨x,x.property.1⟩) (Bmodel Λ hKL) Mmodel hSmQ hMmQ⟩
    · let X := IntervalGaussian.jetNorm (b := Λ) ha c p
      let Y := IntervalGaussian.sourceNorm (b := Λ) ha c p
      have hXY : (∀ z, 0 ≤ X z) ∧ (∀ F, 0 ≤ Y F) :=
        ⟨fun z => IntervalC1.jetNorm_nonneg _ _ _ _ z, fun F => IntervalC1.sourceNorm_nonneg _ _ F⟩
      have hSm : ∀ F, X (Bmodel Λ hKL F) ≤ L/K*Y F := fun F =>
        (show X (Bmodel Λ hKL F) ≤ Cs/K*Y F from by
          linarith only [hsame p (Or.inl rfl) F, hXY.1 (S F), hXY.1 (Shat F)]).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _)
            (zero_le_one.trans hK1)) (hXY.2 F))
      have hMm : ∀ F, X (Mmodel F) ≤ L/K*Y F := fun F =>
        (MagneticWeighted.limit_jetNorm_le hKL hK1 hc hcut F).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hK1)) (hXY.2 F))
      exact existsUnique_truncated_fixedPoint_of_bounds hK1 hKL hc hp
        (hcut.trans (by nlinarith only [mul_nonneg hc.le (sq_nonneg K)]))
        hB.le (by norm_num) hε.le hparam.1 (hCs.le.trans (le_max_left _ _))
        (((le_max_right _ _).trans (le_max_right _ _)).trans hK)
        (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
        (fun x hx => (hmodel x hx).2.2.continuousAt.continuousWithinAt) hgauss
        (fun x hx => (hjet x hx).trans_eq (by rw [abs_of_pos (hmodel x hx).1]))
        (hphase K ((le_max_right Kbase Kphase).trans ((le_max_left _ _).trans hK)) β hβ)
        ⟨fun x => Real.sqrt (β:ℝ)*(x:ℝ), continuous_const.mul continuous_subtype_val⟩
        (fun x => hGlim ⟨x,x.property.1⟩) (Bmodel Λ hKL) Mmodel hSm hMm
    · intro X Xq Yq
      have hXYq : (∀ z, 0 ≤ Xq z) ∧ (∀ F, 0 ≤ Yq F) :=
        ⟨fun z => IntervalC1.jetNorm_nonneg _ _ _ _ z, fun F => IntervalC1.sourceNorm_nonneg _ _ F⟩
      have hShatQ : ∀ F, Xq (Shat F) ≤ L/K*Yq F := fun F =>
        (show Xq (Shat F) ≤ Cs/K*Yq F from by
          linarith only [hsame (p+2) (Or.inr rfl) F, hXYq.1 (S F), hXYq.1 (Bmodel Λ hKL F)]).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _)
            (zero_le_one.trans hK1)) (hXYq.2 F))
      have hMQ : ∀ F, Xq (M F) ≤ L/K*Yq F := fun F =>
        (MagneticWeighted.gauge_jetNorm_le hKL hgeometry.1 hK1 hc hcutq F).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hK1)) (hXYq.2 F))
      exact ⟨fun F => ⟨hShatQ F, hMQ F⟩,
        finite_comparison_contraction hK1 hc (by linarith : p ≤ p+2)
          (hcutq.trans (by nlinarith only [mul_nonneg hc.le (sq_nonneg K)]))
          (by norm_num) hε.le hparam.1 (hCs.le.trans (le_max_left _ _))
          (((le_max_right _ _).trans (le_max_right _ _)).trans hK)
          G hG Shat M hShatQ hMQ⟩
    · intro X Y
      have hXY : (∀ z, 0 ≤ X z) ∧ (∀ F, 0 ≤ Y F) :=
        ⟨fun z => IntervalC1.jetNorm_nonneg _ _ _ _ z, fun F => IntervalC1.sourceNorm_nonneg _ _ F⟩
      have hShatBound : ∀ F, X (Shat F) ≤ L/K*Y F := fun F =>
        (show X (Shat F) ≤ Cs/K*Y F from by
          linarith only [hsame p (Or.inl rfl) F, hXY.1 (S F), hXY.1 (Bmodel Λ hKL F)]).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _)
          (zero_le_one.trans hK1)) (hXY.2 F))
      have hMBound : ∀ F, X (M F) ≤ L/K*Y F := fun F =>
        (MagneticWeighted.gauge_jetNorm_le hKL hgeometry.1 hK1 hc hcut F).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hK1)) (hXY.2 F))
      have hfiniteLip := finite_comparison_contraction (p := p) (q := p) hK1 hc le_rfl
        (hcut.trans (by nlinarith only [mul_nonneg hc.le (sq_nonneg K)]))
        (by norm_num) hε.le hparam.1 (hCs.le.trans (le_max_left _ _))
        (((le_max_right _ _).trans (le_max_right _ _)).trans hK)
        G hG Shat M hShatBound hMBound
      refine ⟨fun F => ⟨hShatBound F, hMBound F⟩, ?_, hfiniteLip⟩
      have hsub : Icc K Λ ⊆ Ico K R := fun x hx => ⟨hx.1, hx.2.trans_lt hgeometry.1⟩
      have hdpos : ∀ x ∈ Ico K R, 0 < d x := fun x hx =>
        (hvalues ⟨x,hx⟩).1.symm ▸ hpositive ⟨x,hx⟩
      have hdK : d K = 1 := (hvalues ⟨K, le_rfl, hKR⟩).1.trans hDK
      have hgauss : ∀ x ∈ Icc K Λ, |d x| ≤ Real.exp (-c*(x^2-K^2)) := fun x hx =>
        (abs_of_pos (hdpos x (hsub hx))).trans_le
          ((show d x ≤ Real.exp (-(4*c)*(x^2-K^2)) from by
            simpa only [hdK, div_one] using
              hregularratio ⟨K, le_rfl, hKR⟩ ⟨x, hsub hx⟩ hx.1).trans
            (ScalarMixedGaussianWeightedBound.exp_rate_mono
              (by linarith only [hc] : c ≤ 4*c) (zero_le_one.trans hK1) hx.1))
      obtain ⟨v, hv, hvnorm⟩ := exists_finite_homogeneous hK1 hKL
        (show 2*Λ ≤ R by linarith only [hwindow, hgeometry.2]) hp hB.le
        (fun x hx => (hjets ⟨x, hsub hx⟩).1.mono hsub)
        (fun x hx => ((hjets ⟨x, hsub hx⟩).2.mono hsub).continuousWithinAt) hgauss
        (fun x hx => (hregularjet ⟨x, hsub hx⟩
          (by linarith only [hx.2, hwindow, hK1, hKL])).trans_eq
            (by rw [abs_of_pos (hdpos x (hsub hx))]))
      refine ⟨v, hv, fun C hC φ h hball => ?_⟩
      have hvC : X (C • v) ≤ r/3 := calc
        X (C • v) = |C| * X v := IntervalC1.jetNorm_smul _ _ _ _ C v
        _ ≤ |C| * ((4+2*B)*(1+K)^(-p)) := mul_le_mul_of_nonneg_left hvnorm (abs_nonneg C)
        _ = (|C| * (4+2*B))*(1+K)^(-p) := by ring
        _ ≤ (ε/3)*(1+K)^(-p) := mul_le_mul_of_nonneg_right
          (hphase K ((le_max_right Kbase Kphase).trans ((le_max_left _ _).trans hK)) β hβ C hC) (by positivity)
        _ = r/3 := by dsimp only [r]; ring
      exact finite_ball_of_small_homogeneous ha (mul_nonneg hε.le (by positivity))
        G v Shat M hvC hfiniteLip φ h hball

end GiantVortex.NonlinearLeft
end
