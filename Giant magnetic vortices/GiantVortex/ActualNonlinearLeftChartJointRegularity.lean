module

public import GiantVortex.ActualCommonJointChartFrames
public import GiantVortex.HalfLineAffineTraceContinuity
public import GiantVortex.HalfLineGaussianPointwiseSum
public import GiantVortex.HalfLineGaussianRateInclusion
public import GiantVortex.HalfLineAffineTraceDerivative
public import GiantVortex.HalfLineNonlinearBoundaryCharacterization
public import GiantVortex.FiniteNonlinearBoundaryCharacterization

/-! Actual nonlinear boundary charts and their uniformly bounded amplitude
derivatives and jointly continuous physical trace families. The limiting families precede the varying logarithmic window. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

set_option backward.isDefEq.respectTransparency false in
theorem exists_actual_common_joint_differentiable_boundary_charts (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) {p : ℝ} (hp : 0 ≤ p) :
    ∃ c Clog₀ Cder : ℝ, 0 < c ∧ (∀ β ∈ J, c < Real.sqrt (β:ℝ)/2) ∧ 0 < Clog₀ ∧ 0 < Cder ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀,
      ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      let ha : -1 < K := by linarith only [hK₀,hK]
      let w := HalfLineGaussian.weight ha c p
      let dw := HalfLineGaussian.derivativeWeight ha c p
      let E := HalfLineC1.Jet K w dw
      let State := WithLp 1 (E × E)
      let r := ε*(1+K)^(-p)
      let I := fun β : Ioo (0:ℝ) 4 =>
        {C : ℝ | |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2}
      (∃ Z dZ : J → ℝ → State, (∀ β : J,
        let Sol := fun C (z : State) =>
          ‖z‖ ≤ r ∧ HalfLineC1.value z.fst ⟨K,le_rfl⟩ = C ∧
          (∃ v q : ℝ → ℝ,
            (∀ x : Ici K, v x = HalfLineC1.velocity z.fst x ∧
              q x = Real.sqrt (β.val:ℝ)+HalfLineC1.velocity z.snd x) ∧
            ∀ x : Ici K,
              HasDerivWithinAt v (((Real.sqrt (β.val:ℝ)*(x:ℝ)+HalfLineC1.value z.snd x)^2-(β.val:ℝ))*
                HalfLineC1.value z.fst x+(β.val:ℝ)*(HalfLineC1.value z.fst x)^3) (Ici K) (x:ℝ) ∧
              HasDerivWithinAt q (2*(Real.sqrt (β.val:ℝ)*(x:ℝ)+HalfLineC1.value z.snd x)*
                (HalfLineC1.value z.fst x)^2) (Ici K) (x:ℝ)) ∧
          Tendsto (HalfLineC1.value z.fst) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
          Tendsto (HalfLineC1.value z.snd) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
          Tendsto (HalfLineC1.velocity z.snd) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0)
        ContDiffOn ℝ 1 (Z β) (I β.val) ∧ ContinuousOn (dZ β) (I β.val) ∧ ∀ C ∈ I β.val,
          0 < C ∧ HasDerivWithinAt (Z β) (dZ β C) (I β.val) C ∧
          HasDerivWithinAt (fun t =>
            ![HalfLineC1.value (Z β t).fst ⟨K,le_rfl⟩,
              Real.sqrt (β.val:ℝ)*K+HalfLineC1.value (Z β t).snd ⟨K,le_rfl⟩,
              -HalfLineC1.velocity (Z β t).fst ⟨K,le_rfl⟩,
              -(Real.sqrt (β.val:ℝ)+HalfLineC1.velocity (Z β t).snd ⟨K,le_rfl⟩)])
            (HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (dZ β C)) (I β.val) C ∧
          ‖dZ β C‖ ≤ Cder*(1+K)^(-p) ∧
          (∀ x : Ici K,
            |HalfLineC1.value (dZ β C).fst x|+|HalfLineC1.value (dZ β C).snd x|+
              (1+(x:ℝ))⁻¹*(|HalfLineC1.velocity (dZ β C).fst x|+|HalfLineC1.velocity (dZ β C).snd x|) ≤
              (Cder*(1+K)^(-p))*HalfLineGaussian.weight ha (c/2) p x) ∧
          ‖Z β C‖ ≤ r/2 ∧ Sol C (Z β C) ∧ ∀ z : State, Sol C z → z = Z β C) ∧
        ContinuousOn (fun t : J × ℝ =>
          ![HalfLineC1.value (Z t.1 t.2).fst ⟨K,le_rfl⟩,
            Real.sqrt (t.1.val:ℝ)*K+HalfLineC1.value (Z t.1 t.2).snd ⟨K,le_rfl⟩,
            -HalfLineC1.velocity (Z t.1 t.2).fst ⟨K,le_rfl⟩,
            -(Real.sqrt (t.1.val:ℝ)+HalfLineC1.velocity (Z t.1 t.2).snd ⟨K,le_rfl⟩)])
          {t | t.2 ∈ I t.1.val} ∧
        ContinuousOn (fun t : J × ℝ => HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (dZ t.1 t.2))
          {t | t.2 ∈ I t.1.val}) ∧
      (∀ Clog : ℝ, Clog₀ ≤ Clog → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
        ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
        ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let Λ := Clog*Real.sqrt (Real.log R)
        let Γ₀ : ℝ → ℝ := fun x => (n : ℝ)/(R-x)-n*(R-x)/R^2
        let V₀ : ℝ → ℝ := fun x => (Γ₀ x)^2-(β : ℝ)-1/(4*(R-x)^2)
        ∃ hKL : K < Λ, ∃ hLR : Λ < R, 2*Λ < R-1 ∧ ∃ D Dp : C(Ico K R, ℝ), ∃ d dp : ℝ → ℝ,
          D ⟨K, le_rfl, hKL.trans hLR⟩ = 1 ∧
          (∀ x : Ico K R, d x = D x ∧ dp x = Dp x) ∧
          (∀ x : Ico K R, 0 < D x ∧
            HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
            HasDerivWithinAt dp (V₀ x*D x) (Ico K R) (x : ℝ)) ∧
          (∃ a : ℝ, 0 < a ∧ Tendsto
            (fun x : Ico K R => D x/(R-x)^((n : ℝ)+1/2))
            (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
          let Sol := fun C (z : IntervalC1.Jet K Λ × IntervalC1.Jet K Λ) =>
            IntervalGaussian.jetNorm ha c p z.1+IntervalGaussian.jetNorm ha c p z.2 ≤ r ∧
            IntervalC1.value z.1 ⟨K,le_rfl,hKL.le⟩ = C ∧
            (∃ v q : ℝ → ℝ,
              (∀ x : Icc K Λ, v x = IntervalC1.velocity z.1 x ∧
                q x = (n:ℝ)/(R-x)^2+n/R^2+IntervalC1.velocity z.2 x) ∧
              ∀ x : Icc K Λ,
                HasDerivWithinAt v (IntervalC1.velocity z.1 x/(R-x)+
                  ((Γ₀ x+IntervalC1.value z.2 x)^2-β)*IntervalC1.value z.1 x+
                    (β:ℝ)*(IntervalC1.value z.1 x)^3) (Icc K Λ) (x:ℝ) ∧
                HasDerivWithinAt q (((n:ℝ)/(R-x)^2+n/R^2+IntervalC1.velocity z.2 x)/(R-x)+
                  (Γ₀ x+IntervalC1.value z.2 x)/(R-x)^2+
                    2*(Γ₀ x+IntervalC1.value z.2 x)*(IntervalC1.value z.1 x)^2) (Icc K Λ) (x:ℝ)) ∧
            (Real.sqrt (R-Λ)*IntervalC1.value z.1 ⟨Λ,hKL.le,le_rfl⟩)*dp Λ-
              (Real.sqrt (R-Λ)*IntervalC1.velocity z.1 ⟨Λ,hKL.le,le_rfl⟩-
                IntervalC1.value z.1 ⟨Λ,hKL.le,le_rfl⟩/(2*Real.sqrt (R-Λ)))*d Λ = 0 ∧
            IntervalC1.value z.2 ⟨Λ,hKL.le,le_rfl⟩ = 0 ∧
            IntervalC1.velocity z.2 ⟨Λ,hKL.le,le_rfl⟩ = 0
          ∃ Zn : ℝ → IntervalC1.Jet K Λ × IntervalC1.Jet K Λ,
            ContDiffOn ℝ 1 Zn (I β) ∧ ∀ C ∈ I β,
              IntervalGaussian.jetNorm ha c p (Zn C).1 +
                IntervalGaussian.jetNorm ha c p (Zn C).2 ≤ r/2 ∧
              Sol C (Zn C) ∧ ∀ z, Sol C z → z = Zn C) := by
  obtain ⟨c,Clog₀,Cs,B,L,hc,hcβ,hClog₀,_hCs,hB,_hL,_hCsL,_hLs,_hLm,hfamily⟩ :=
    ActualCommonJointChartFrames.exists_uniform_joint_differentiable_chart_estimates J hJ hJo p hp
  let Cder := (3/2:ℝ)*(1+B)
  have hCder : 0 < Cder := mul_pos (by norm_num) (by linarith only [hB])
  refine ⟨c,Clog₀,Cder,hc,hcβ,hClog₀,hCder,?_⟩
  intro ε hε
  obtain ⟨K₀,hK₀,hKfamily⟩ := hfamily ε hε
  refine ⟨K₀,(by linarith only [hK₀]),?_⟩
  intro K hK ha w dw E State r I
  obtain ⟨hcutq,_hlarge,_hphase,hlim,hmaps⟩ := hKfamily K hK
  have hK1 : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 4).trans (hK₀.trans hK)
  have hcut : p ≤ c/2*K^2 := (by linarith : p ≤ p+2).trans hcutq
  have hr : 0 ≤ r := mul_nonneg hε.le (Real.rpow_nonneg (by linarith only [hK1]) _)
  constructor
  · obtain ⟨Z,dZ,hlim,hZjoint,hDjoint⟩ := hlim
    refine ⟨Z,dZ,?_,?_,hDjoint⟩
    · intro β Sol
      obtain ⟨dm,dmp,hdmK,hdmlim,hmodel,hjet,hratio,hZs,hdZc,hdZ,hZ⟩ := hlim β
      have hratio2 : ∀ x ∈ Ici K, ∀ t ∈ Ici x,
          dm t/dm x ≤ Real.exp (-(2*c)*(t^2-x^2)) := fun x hx t ht =>
        (hratio x hx t ht).trans (ScalarMixedGaussianWeightedBound.exp_rate_mono
          (by linarith only [hc] : 2*c ≤ 4*c) ((zero_le_one.trans hK1).trans hx) ht)
      refine ⟨hZs,hdZc,?_⟩
      intro C hC
      have hph := ((interfaceOrbit_characterization β.val).2.1 (-K)).1
      have hCpos : 0 < C := by
        have habs : |C-(interfaceOrbit β.val).1 (-K)| ≤ (interfaceOrbit β.val).1 (-K)/2 := hC
        have hh := (abs_le.mp habs).1
        linarith only [hh,hph]
      have htrace := HalfLineC1.hasDerivWithinAt_affine_leftTrace ⟨K,le_rfl⟩
        (Real.sqrt (β.val:ℝ)*K) (Real.sqrt (β.val:ℝ)) (hdZ C hC).1
      rw [← HalfLineC1.leftTraceCLM_apply] at htrace
      refine ⟨hCpos,(hdZ C hC).1,htrace,(hdZ C hC).2,?_,?_⟩
      · intro x
        exact (HalfLineGaussian.pointwise_sum_le ha (dZ β C) x).trans
          (mul_le_mul (hdZ C hC).2
            (HalfLineGaussian.weight_mono_rate (zero_le_one.trans hK1)
              (by linarith only [hc] : c/2 ≤ c) x)
            (HalfLineGaussian.weight_pos ha c p x).le (by positivity))
      · have hiff := fun φ g => halfLine_integral_iff_nonlinear_boundary (C := C)
          hK1 hc hp hcut hB.le β.val.property.1 β.val.property.2.le
          (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
          (fun x hx => (hmodel x hx).2.2.hasDerivWithinAt)
          hdmK (fun x hx => (hmodel x hx).1) hdmlim hratio2 hjet φ g
        exact ⟨(hZ C hC).1,⟨(hZ C hC).1.trans (half_le_self hr),
          (hiff (Z β C).fst (Z β C).snd).mp (hZ C hC).2.1⟩,
          fun z hz => (hZ C hC).2.2 z hz.1 ((hiff z.fst z.snd).mpr hz.2)⟩
    · have hsqrt : Continuous (fun t : J × ℝ => Real.sqrt (t.1.val:ℝ)) :=
        Real.continuous_sqrt.comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
      exact HalfLineC1.continuousOn_affine_leftTrace
        (w := w) (dw := dw) (s := {t : J × ℝ | t.2 ∈ I t.1.val})
        (fun t : J × ℝ => Z t.1 t.2) ⟨K,le_rfl⟩
        (fun t => Real.sqrt (t.1.val:ℝ)*K) (fun t => Real.sqrt (t.1.val:ℝ))
        (hsqrt.mul_const K).continuousOn hsqrt.continuousOn hZjoint
  · intro Clog hClog
    obtain ⟨_Ccmp,_hCcmp,N,hN,hfinite⟩ := hmaps Clog hClog
    refine ⟨N,hN,?_⟩
    intro β hβ n hn U hU hmin R Λ Γ₀ V₀
    obtain ⟨_dm,_dmp,_hdmK,_hdmlim,_hmodel,_hjet,_hratio,_hchart,
      _Bmodel,_hBvalues,_hBchar,hradial⟩ := hfinite β hβ
    obtain ⟨hKL,hwindow,hKR,D,Dp,d,dp,hDK,hvalues,hpositive,hjets,hFrob,
      _hregularjet,_hregularratio,hoperators⟩ := hradial n hn U hU hmin
    obtain ⟨S,Shat,hS,_hSchar,hShat,_hsame,_hcomparison,G,hG,M,hM,_hMbound,
      v,hv,_hvnorm,Zn,hZs,hZ⟩ := hoperators Λ hKL le_rfl
    have hLR : Λ < R := by linarith only [hKL,hwindow,hK1]
    have hgeom : 2*Λ < R-1 := by linarith only [hKL,hwindow,hK1]
    refine ⟨hKL,hLR,hgeom,D,Dp,d,dp,hDK,hvalues,
      fun x => ⟨hpositive x,(hjets x).1,(hjets x).2⟩,hFrob,?_⟩
    intro Sol
    have hsub : Icc K Λ ⊆ Ico K R := fun x hx => ⟨hx.1,hx.2.trans_lt hLR⟩
    have hd : ∀ x ∈ Icc K Λ, HasDerivWithinAt d (dp x) (Icc K Λ) x :=
      fun x hx => (hjets ⟨x,hsub hx⟩).1.mono hsub
    have hdp : ∀ x ∈ Icc K Λ, HasDerivWithinAt dp (V₀ x*d x) (Icc K Λ) x :=
      fun x hx => ((hjets ⟨x,hsub hx⟩).2.mono hsub).congr_deriv
        (congrArg (V₀ x*·) (hvalues ⟨x,hsub hx⟩).1.symm)
    have hdK : d K = 1 := (hvalues ⟨K,le_rfl,hKR⟩).1.trans hDK
    have hpos : ∀ x ∈ Icc K Λ, 0 < d x := fun x hx =>
      (hvalues ⟨x,hsub hx⟩).1.symm ▸ hpositive ⟨x,hsub hx⟩
    let e := WithLp.prodContinuousLinearEquiv 1 ℝ (IntervalC1.Jet K Λ) (IntervalC1.Jet K Λ)
    refine ⟨fun C => e (Zn C),e.contDiff.comp_contDiffOn hZs,?_⟩
    intro C hC
    have hiff := fun φ H => finite_integral_iff_nonlinear_boundary (C := C)
      hKL hLR hd hdp hdK hpos G hG v hv S Shat M hS hShat hM φ H
    refine ⟨(hZ C hC).1,⟨(hZ C hC).1.trans (half_le_self hr),
      (hiff (Zn C).fst (Zn C).snd).mp (hZ C hC).2.1⟩,?_⟩
    intro z hz
    exact (e.apply_symm_apply z).symm.trans
      (congrArg e ((hZ C hC).2.2 (e.symm z) hz.1 ((hiff z.1 z.2).mpr hz.2)))

end GiantVortex.NonlinearLeft
end
