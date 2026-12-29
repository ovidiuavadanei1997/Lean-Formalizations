module

public import GiantVortex.ActualCommonJointChartFrames
public import GiantVortex.HalfLineBoundaryChartProperties
public import GiantVortex.HalfLineAffineTraceContinuity
public import GiantVortex.HalfLineGaussianPointwiseSum
public import GiantVortex.HalfLineGaussianRateInclusion
public import GiantVortex.HalfLineAffineTraceDerivative
public import GiantVortex.HalfLineNonlinearBoundaryCharacterization
public import GiantVortex.FiniteBoundaryChartProperties
public import GiantVortex.NonlinearHalfLineFrameCongruence

public import GiantVortex.ActualRetainedScalarSlopeComparison
public import GiantVortex.ActualAffineBackgroundComparison
public import GiantVortex.RegularHomogeneousChartComparison
public import GiantVortex.NonlinearFiniteHalfLineComparison
public import GiantVortex.FiniteChartOperatorComparisonInputs
public import GiantVortex.ScalarHalfLineFrameCongruence
public import GiantVortex.NonlinearTwoMapComparison
public import GiantVortex.TruncatedNonlinearFixedPoint
public import GiantVortex.HalfLineGaussianRestriction
public import GiantVortex.ChartComparisonPointwise

/-! Actual nonlinear boundary charts and their uniformly bounded amplitude
derivatives and jointly continuous physical trace families. The limiting families precede the varying logarithmic window. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

theorem exists_actual_common_compared_boundary_charts (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) {p : ℝ} (hp : 0 ≤ p) :
    ∃ c Clog₀ Cder : ℝ, 0 < c ∧ (∀ β ∈ J, c < Real.sqrt (β:ℝ)/2) ∧ 0 < Clog₀ ∧ 0 < Cder ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀,
      ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      let ha : -1 < K := by linarith only [hK₀,hK]
      let w := HalfLineGaussian.weight ha c p
      let dw := HalfLineGaussian.derivativeWeight ha c p
      let E := HalfLineC1.Jet K w dw
      let State := WithLp 1 (E × E)
      let _ : NormedSpace ℝ State := WithLp.instProdNormedSpace 1 ℝ E E
      let r := ε*(1+K)^(-p)
      let I := fun β : Ioo (0:ℝ) 4 =>
        {C : ℝ | |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2}
      ∃ Z dZ : J → ℝ → State, (∀ β : J,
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
          {t | t.2 ∈ I t.1.val} ∧
      (∀ Clog : ℝ, Clog₀ ≤ Clog → ∃ Ccmp : ℝ, 0 < Ccmp ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, ∀ hβ : β ∈ J,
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
              Sol C (Zn C) ∧ (∀ z, Sol C z → z = Zn C) ∧
              ∀ x : Icc K Λ,
                |IntervalC1.value (Zn C).1 x-HalfLineC1.value (Z ⟨β,hβ⟩ C).fst ⟨x,x.property.1⟩|+
                (1+(x:ℝ))⁻¹*|IntervalC1.velocity (Zn C).1 x-HalfLineC1.velocity (Z ⟨β,hβ⟩ C).fst ⟨x,x.property.1⟩|+
                |IntervalC1.value (Zn C).2 x-HalfLineC1.value (Z ⟨β,hβ⟩ C).snd ⟨x,x.property.1⟩|+
                (1+(x:ℝ))⁻¹*|IntervalC1.velocity (Zn C).2 x-HalfLineC1.velocity (Z ⟨β,hβ⟩ C).snd ⟨x,x.property.1⟩| ≤
                  Ccmp/R*IntervalGaussian.weight ha (c/2) p x) := by
  obtain ⟨c,ClogOld,Cs,B,L,hc,hcβ,hClogOld,hCs,hB,hL,hCsL,hLs,hLm,hfamily⟩ :=
    ActualCommonJointChartFrames.exists_uniform_joint_differentiable_chart_estimates J hJ hJo p hp
  obtain ⟨Q,hQ,Kslope,hKslope,ClogSlope,hClogSlope,hslope⟩ :=
    ActualScalarComparisonInputs.exists_retained_frame_slope_comparison J hJ hJo
  obtain ⟨A,hA,Na,hNa,haffine⟩ := exists_actual_affine_background_bounds J hJ hJo
  let Clog₀ := max ClogOld (max ClogSlope (1+1/(c/8)))
  let Cder := (3/2:ℝ)*(1+B)
  have hCder : 0 < Cder := mul_pos (by norm_num) (by linarith only [hB])
  refine ⟨c,Clog₀,Cder,hc,hcβ,hClogOld.trans_le (le_max_left _ _),hCder,?_⟩
  intro ε hε
  obtain ⟨Kold,hKold,hKfamily⟩ := hfamily ε hε
  let K₀ := max Kold Kslope
  have hK₀ : 1 ≤ K₀ := (by norm_num : (1:ℝ) ≤ 4).trans (hKold.trans (le_max_left _ _))
  refine ⟨K₀,hK₀,?_⟩
  intro K hK ha w dw E State inst r I
  obtain ⟨hcutq,hlarge,hphase,hlim,hmaps⟩ := hKfamily K ((le_max_left _ _).trans hK)
  have hK1 : 1 ≤ K := hK₀.trans hK
  have hcut : p ≤ c/2*K^2 := (by linarith : p ≤ p+2).trans hcutq
  have hr : 0 ≤ r := mul_nonneg hε.le (Real.rpow_nonneg (by linarith only [hK1]) _)
  obtain ⟨Z,dZ,hlim,hZjoint,hDjoint⟩ := hlim
  have hprops := halfLine_boundary_chart_properties hK1 hc hp hcut hB hε.le
    Z dZ ⟨hlim,hZjoint,hDjoint⟩
  refine ⟨Z,dZ,hprops.1,hprops.2.1,hprops.2.2,?_⟩
  obtain ⟨Htail,hHtail,htail⟩ := exists_uniform_finite_halfLine_comparison
    hK1 hc hp hcutq hB.le hL.le hε.le hlarge
  intro Clog hClog
  obtain ⟨Ds,hDs,Nm,hNm,hfinite⟩ := hmaps Clog ((le_max_left _ _).trans hClog)
  obtain ⟨Ns,hNs,hslopes⟩ := hslope K ((le_max_right _ _).trans hK) Clog
    (((le_max_left _ _).trans (le_max_right _ _)).trans hClog)
  let Dv := 2*(2*((2*(1+B)+1)*Q)+2*B+4)*(1+K)
  let Dm := 32/c^3+16/c^2
  let W := (1+K)^p
  let Hs := (12*W*r+15*W^2*r^2/K)*r
  let Hm := (24*W*r+6*W^2*r^2/K)*r
  let Hg := 2*A*r^2*W
  let D := (ε/3)*Dv+2*(L/K)*Hg+Ds*Hs+Dm*Hm
  let De := (3/2:ℝ)*(D+Htail)
  let Ccmp := |2*De*(1+K)^2|+1
  have hDv : 0 ≤ Dv := by dsimp only [Dv]; positivity
  have hDm : 0 ≤ Dm := by dsimp only [Dm]; positivity
  have hCcmp : 0 < Ccmp := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  let N := max Nm (max Ns Na)
  have hN : 2 ≤ N := hNm.trans (le_max_left _ _)
  refine ⟨Ccmp,hCcmp,N,hN,?_⟩
  intro β hβ n hn U hU hmin R Λ Γ₀ V₀
  obtain ⟨hR2,_hKLs,_hhalfs,hsmall,hslopes⟩ :=
    hslopes β hβ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) U hU hmin
  obtain ⟨hRp,hq,hbackground⟩ :=
    haffine β hβ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) U hU hmin
  obtain ⟨dm,dmp,hdmK,hdmlim,hmodel,hjet,hratio,_hchart,
    Bmodel,hBvalues,_hBchar,hradial⟩ := hfinite β hβ
  obtain ⟨hKL,hwindow,hKR,Dframe,Dp,d,dp,hDK,hvalues,hpositive,hjets,hFrob,
    hregularjet,hregularratio,hoperators⟩ :=
    hradial n ((le_max_left _ _).trans hn) U hU hmin
  obtain ⟨S,Shat,hS,_hSchar,hShat,hsame,hcomparison,G,hG,M,hM,hMbound,
    v,hv,_hvnorm,Zn,hZs,hZ⟩ := hoperators Λ hKL le_rfl
  have hLR : Λ < R := by linarith only [hKL,hwindow,hK1]
  have hgeom : 2*Λ < R-1 := by linarith only [hKL,hwindow,hK1]
  refine ⟨hKL,hLR,hgeom,Dframe,Dp,d,dp,hDK,hvalues,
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
  have hparam : |(β:ℝ)| ≤ 4 ∧ Real.sqrt (β:ℝ) ≤ 2 :=
    ⟨(abs_of_pos β.property.1).trans_le β.property.2.le,
      Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa only [show (2:ℝ)^2=4 by norm_num]
        using β.property.2.le⟩⟩
  let Ginf : C(Ici K,ℝ) := ⟨fun x => Real.sqrt (β:ℝ)*(x:ℝ),
    continuous_const.mul continuous_subtype_val⟩
  let Gm : C(Icc K Λ,ℝ) := ⟨fun x => Real.sqrt (β:ℝ)*(x:ℝ),
    continuous_const.mul continuous_subtype_val⟩
  have hGinf : ∀ x : Ici K, |Ginf x| ≤ 6*(1+(x:ℝ)) := fun x => by
    have hx : 0 ≤ (x:ℝ) := (zero_le_one.trans hK1).trans x.property
    exact (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx)).trans_le
      ((mul_le_mul_of_nonneg_right hparam.2 hx).trans (by linarith only [hx]))
  have hGb : ∀ x : Icc K Λ, |G x| ≤ 6*(1+(x:ℝ)) := fun x => by
    rw [hG x]
    obtain ⟨h0,hb⟩ := EmptyCore.half_window_gauge_bounds (Nat.cast_nonneg n) hR2.le
      ((zero_le_one.trans hK1).trans x.property.1)
      (by linarith only [x.property.2,hwindow,hKL,hK1]) hq
    exact (abs_of_nonneg h0).trans_le (hb.trans (by linarith))
  have hGdef : ∀ x : Icc K Λ, |G x-Gm x| ≤ A/R*(1+(x:ℝ))^2 := fun x => by
    rw [hG x]
    exact (hbackground x ((zero_le_one.trans hK1).trans x.property.1)
      (by linarith only [x.property.2,hwindow,hKL,hK1])).1
  let Mm := ContinuousIntervalMagneticLimit.linearMap hKL
  obtain ⟨hscalar,hMmb,hMc⟩ := finite_chart_operator_comparison_inputs hK1 hKL hLR hc hcutq hRp
    (by linarith only [hwindow,hKL,hK1]) hCsL hLm S Shat (Bmodel Λ hKL) M hsame hM
  have hhom : ∀ vm : IntervalC1.Jet K Λ, (∀ x, IntervalC1.value vm x = dm x) →
      IntervalGaussian.jetNorm ha c (p+2) (v-vm) ≤ Dv/R := fun vm hvm =>
    regular_homogeneous_chart_comparison hK1 hKL hLR hRp
      (by linarith only [hwindow,hKL,hK1]) hc hp hcutq hQ.le hB.le hdK hdmK hd
      (fun x hx => ((hjets ⟨x,hsub hx⟩).2.mono hsub).continuousWithinAt) hpos
      hregularjet hregularratio (fun x hx => ⟨(hmodel x hx).1,(hmodel x hx).2.1⟩)
      (fun x hx => (hmodel x hx).2.2.continuousAt.continuousWithinAt) hjet hratio
      (hslopes hKR Dframe Dp d dp hDK hvalues hjets
        (by obtain ⟨a,_ha,halim⟩ := hFrob; exact ⟨a,halim⟩) dm dmp hdmK hdmlim hmodel)
      hsmall v vm hv hvm
  obtain ⟨dm0,dmp0,hdm0K,hdm0lim,hmodel0,_hjet0,_hratio0,_hZlimC1,_hdZlimc,_hdZlim,hZlim⟩ := hlim ⟨β,hβ⟩
  have hframe := ScalarHalfLine.normalized_weber_frames_eq β.property.1
    (fun x hx => ⟨(hmodel0 x hx).2.1.hasDerivWithinAt,(hmodel0 x hx).2.2.hasDerivWithinAt⟩)
    (fun x hx => ⟨(hmodel x hx).2.1.hasDerivWithinAt,(hmodel x hx).2.2.hasDerivWithinAt⟩)
    (fun x hx => (hmodel0 x hx).1) hdm0lim hdmlim hdm0K hdmK
  set_option backward.isDefEq.respectTransparency false in
  refine finite_boundary_chart_properties (N := (n:ℝ)) (β := (β:ℝ)) ha hr (I β)
    hKL hLR hd hdp hdK hpos G hG v hv S Shat M hS hShat hM Zn hZs hZ
    (fun C (z : IntervalC1.Jet K Λ × IntervalC1.Jet K Λ) =>
∀ x : Icc K Λ,
                |IntervalC1.value z.1 x-HalfLineC1.value (Z ⟨β,hβ⟩ C).fst ⟨x,x.property.1⟩|+
                (1+(x:ℝ))⁻¹*|IntervalC1.velocity z.1 x-HalfLineC1.velocity (Z ⟨β,hβ⟩ C).fst ⟨x,x.property.1⟩|+
                |IntervalC1.value z.2 x-HalfLineC1.value (Z ⟨β,hβ⟩ C).snd ⟨x,x.property.1⟩|+
                (1+(x:ℝ))⁻¹*|IntervalC1.velocity z.2 x-HalfLineC1.velocity (Z ⟨β,hβ⟩ C).snd ⟨x,x.property.1⟩| ≤
                  Ccmp/R*IntervalGaussian.weight ha (c/2) p x) ?_
  intro C hC
  have hCbound : |C| ≤ ε/3 :=
    (le_mul_of_one_le_right (abs_nonneg C) (by linarith only [hB] : 1 ≤ 4+2*B)).trans
      (hphase β hβ C hC)
  have hZnorm : ‖(Z ⟨β,hβ⟩ C).fst‖+‖(Z ⟨β,hβ⟩ C).snd‖ ≤ r := by
    rw [← WithLp.prod_norm_eq_of_L1]
    exact (hZlim C hC).1.trans (half_le_self hr)
  have hZeq := nonlinear_halfLine_fixedPoint_frame_congr
    (fun x hx => (hframe x hx).1) Ginf
    (HalfLineC1.value (Z ⟨β,hβ⟩ C).fst) (HalfLineC1.value (Z ⟨β,hβ⟩ C).snd) (hZlim C hC).2.1
  have hh := htail β ((interfaceOrbit β).1 (-K)) C Λ R A Ds Dm Dv (ε/3)
    hparam.1 hKL (by linarith only [hR2]) hA.le hDs.le hDm hDv hCbound
    (hphase β hβ) hC
    (logarithmic_tail_le_inv_sq hc
      (((le_max_right _ _).trans (le_max_right _ _)).trans hClog) (by linarith only [hR2]))
    G hGb Ginf hGinf Gm (fun _ => rfl) hGdef dm dmp hdmK
    (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
    (fun x hx => (hmodel x hx).2.2.continuousAt.continuousWithinAt)
    (fun x hx => (hmodel x hx).1) hratio hjet Shat (Bmodel Λ hKL) M (hBvalues Λ hKL)
    (fun F => (hscalar p (Or.inl rfl) F).2) (hMmb p (Or.inl rfl))
    (fun F => (hscalar (p+2) (Or.inr rfl) F).1)
    (fun F => (hscalar (p+2) (Or.inr rfl) F).2)
    (hMbound (p+2) (Or.inr rfl)) (hMmb (p+2) (Or.inr rfl))
    hcomparison hMc v hhom (Z ⟨β,hβ⟩ C).fst (Z ⟨β,hβ⟩ C).snd hZnorm hZeq
    ((Zn C).fst,(Zn C).snd) ((hZ C hC).1.trans (half_le_self hr)) (hZ C hC).2.1.1 (hZ C hC).2.1.2
  intro x
  exact (hh x).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      ((le_abs_self (2*De*(1+K)^2)).trans (le_add_of_nonneg_right zero_le_one)) hRp.le)
    (IntervalGaussian.weight_pos ha (c/2) p x).le)
end GiantVortex.NonlinearLeft
end
