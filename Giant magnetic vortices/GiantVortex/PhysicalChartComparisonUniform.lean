module

public import GiantVortex.PhysicalChartComparisonEstimate
public import GiantVortex.ActualPhysicalEndpointGaussian
public import GiantVortex.ActualScalarGaussianBoundsRegular
public import GiantVortex.PhysicalCoreJetWeighted
public import GiantVortex.PhysicalCoreJetEquations
public import GiantVortex.PhysicalCoreBackgroundBounds
public import GiantVortex.CommonFiniteGaussianGreenBounds
public import GiantVortex.FiniteGaussianHomogeneous
public import GiantVortex.GaussianIntervalRateComparison
public import GiantVortex.IntervalGaussianPointwiseSum
import Mathlib.Tactic.Positivity

/-! Uniform comparison with any supplied solution in the original strong
Gaussian ball. The auxiliary rate is used only for the proof; neither the
supplied chart nor its original norm is replaced. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore
open IntervalC1 NonlinearLeft

/-- Actual data discharge all weak-ball, Green and endpoint estimates. -/
theorem exists_uniform_physical_chart_comparison
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (p cStrong ε : ℝ) (hp : 0 ≤ p) (hcStrong : 0 < cStrong) (hε : 0 < ε) :
    ∃ K₀ : ℝ, 4 ≤ K₀ ∧ ∃ Clog₀ cErr : ℝ, 0 < Clog₀ ∧ 0 < cErr ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ Cerr : ℝ, 0 < Cerr ∧
        ∀ Clog : ℝ, Clog₀ ≤ Clog → ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
            ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
            ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
              let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
              let T := Clog * Real.sqrt (Real.log R)
              let Φ : ℝ → ℝ := fun η => U.1 (R-η)
              let Γ₀ : ℝ → ℝ := fun η => (n:ℝ)/(R-η)-n*(R-η)/R^2
              let H : ℝ → ℝ := fun η => (n:ℝ)/(R-η)*U.2 (R-η)-Γ₀ η
              ∃ hKT : K < T, ∃ hTR : T < R, ∃ ha : -1 < K, 2*T < R-1 ∧
                ∀ D E : C(Ico K R, ℝ),
                  D ⟨K,le_rfl,hKT.trans hTR⟩ = 1 →
                  (∃ F Fp : ℝ → ℝ, (∀ x : Ico K R, F x = D x ∧ Fp x = E x) ∧
                    ∀ x : Ico K R, HasDerivWithinAt F (E x) (Ico K R) (x:ℝ) ∧
                    HasDerivWithinAt Fp ((Γ₀ x^2-(β:ℝ)-1/(4*(R-x)^2))*D x)
                      (Ico K R) (x:ℝ)) →
                  (∃ a : ℝ, 0 < a ∧ Tendsto
                    (fun x : Ico K R => D x/(R-x)^((n:ℝ)+1/2))
                    (comap (fun x : Ico K R => (x:ℝ)) (𝓝[<] R)) (𝓝 a)) →
                  ∀ ψ k : Jet K T,
                    (IntervalGaussian.jetNorm ha cStrong p ψ+
                       IntervalGaussian.jetNorm ha cStrong p k ≤ ε*(1+K)^(-p)) →
                    value ψ ⟨K,le_rfl,hKT.le⟩ = Φ K →
                    (∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity ψ))
                      (velocity ψ x/(R-x)+((Γ₀ x+value k x)^2-(β:ℝ))*value ψ x+
                        (β:ℝ)*(value ψ x)^3) (Icc K T) (x:ℝ)) →
                    (∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity k))
                      (velocity k x/(R-x)+value k x/(R-x)^2+
                        2*(Γ₀ x+value k x)*(value ψ x)^2) (Icc K T) (x:ℝ)) →
                    ((Real.sqrt (R-T)*value ψ ⟨T,hKT.le,le_rfl⟩)*E ⟨T,hKT.le,hTR⟩-
                      (Real.sqrt (R-T)*velocity ψ ⟨T,hKT.le,le_rfl⟩-
                        value ψ ⟨T,hKT.le,le_rfl⟩/(2*Real.sqrt (R-T)))*D ⟨T,hKT.le,hTR⟩=0) →
                    value k ⟨T,hKT.le,le_rfl⟩=0 → velocity k ⟨T,hKT.le,le_rfl⟩=0 →
                    ∀ x : Icc K T,
                      |Φ x-value ψ x|+(1+(x:ℝ))⁻¹*|deriv Φ x-velocity ψ x| ≤
                        Cerr*Real.exp (-cErr*T^2) ∧
                      |H x-value k x|+(1+(x:ℝ))⁻¹*|deriv H x-velocity k x| ≤
                        Cerr*Real.exp (-cErr*T^2) := by
  obtain ⟨aP,haP,hphysical⟩ := exists_uniform_physical_core_small_ball J hJ
  obtain ⟨KP,hKP,NP,hNP,hphysical⟩ := hphysical ε hε
  obtain ⟨a,ha,l,_hl,B,hB,KR,hKR,hregular⟩ :=
    ActualScalarGaussianBounds.exists_regular_estimates J hJ
  obtain ⟨KE,hKE,ClE,hClE,cE,CE,hcE,hCE,hendpoint⟩ :=
    exists_uniform_actual_physical_endpoint_gaussian J hJ
  obtain ⟨NB,hNB,hbackground⟩ := exists_uniform_physical_core_background_bound J hJ
  let c := min cStrong (min aP (min (a/8) (cE/4)))
  have hc : 0 < c := lt_min hcStrong (lt_min haP (lt_min (by positivity) (by positivity)))
  have hcStrong' : c ≤ cStrong := min_le_left _ _
  have hcP : c ≤ aP := (min_le_right _ _).trans (min_le_left _ _)
  have hca : c ≤ a/8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcE' : c ≤ cE/4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨L,hL,hgreen⟩ := exists_common_finite_green_bound hc hB.le
  let K₀ := max KE (max KP (max KR (max (Real.sqrt (2*p/c)) (3*(6*L*6*ε+21*L*ε^2)))))
  refine ⟨K₀,hKE.trans (le_max_left _ _),max ClE (1+Real.sqrt (8/cE)),cE/2,
    hClE.trans_le (le_max_left _ _),half_pos hcE,fun K hK => ?_⟩
  have hKEK : KE ≤ K := (le_max_left _ _).trans hK
  have hKPK : KP ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKRK : KR ≤ K := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hK
  have hK1 : 1 ≤ K := by linarith only [hKE,hKEK]
  have hKs : Real.sqrt (2*p/c) ≤ K :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK
  have hlarge : 3*(6*L*6*ε+21*L*ε^2) ≤ K :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hK
  have hcut : p ≤ (c/2)*K^2 := by
    have h := (div_le_iff₀ hc).mp (Real.sqrt_le_iff.mp hKs).2
    nlinarith only [h]
  have hcut' : p ≤ 2*c*K^2 := by nlinarith only [hcut,mul_nonneg hc.le (sq_nonneg K)]
  let A := 2*(1+B)*(1/a+B/a+1)
  have hA : 0 < A := by dsimp only [A]; positivity
  let C := (3/2:ℝ)*(CE*(A+6))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C*(1+K)^p,mul_pos hC (Real.rpow_pos_of_pos (by linarith only [hK1]) p),?_⟩
  intro Clog hClog
  obtain ⟨NR,hNR,hr⟩ := hregular K hKRK
  obtain ⟨NE,hNE,he⟩ := hendpoint K hKEK Clog ((le_max_left _ _).trans hClog)
  refine ⟨max NP (max NB (max NR NE)),hNP.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin R T Φ Γ₀ H
  have hnP : NP ≤ n := (le_max_left _ _).trans hn
  have hnB : NB ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnR : NR ≤ n := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hnE : NE ≤ n := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  obtain ⟨hKT,hTR,hquarter,hgeom,hend⟩ := he β hβ n hnE U hU hmin
  refine ⟨hKT,hTR,by linarith only [hK1],hgeom,?_⟩
  intro D E hDK hODE hlim ψ k hball hleft hψ hk hWψ hkT hkpT
  have hn1 : 1 ≤ n := (by decide : 1 ≤ 2).trans (hNP.trans hnP)
  have hR2 : 2 ≤ R := by linarith only [hK1,hKT,hquarter]
  have hhalf : 2*T ≤ R := by linarith only [hR2,hquarter]
  have hwindow : 1+T ≤ R := by linarith only [hK1,hKT,hgeom]
  have hK' : -1 < K := by linarith only [hK1]
  obtain ⟨_,Z,hZ,hZball⟩ := hphysical K hKPK c hcP p hp β hβ n hnP U hU hmin T hKT hquarter
  have hchartball : IntervalGaussian.jetNorm hK' c p ψ+
      IntervalGaussian.jetNorm hK' c p k ≤ ε*(1+K)^(-p) :=
    (add_le_add (IntervalGaussian.jetNorm_mono_rate hK' (zero_le_one.trans hK1) p hcStrong' ψ)
      (IntervalGaussian.jetNorm_mono_rate hK' (zero_le_one.trans hK1) p hcStrong' k)).trans hball
  have hendata := hend D E hDK hODE hlim
  obtain ⟨d,dp,hvalues,hjets⟩ := hODE
  obtain ⟨hreg,hratio,_⟩ := hr β hβ n hnR U hU hmin (hKT.trans hTR) D E d dp
    hDK hvalues hjets hlim
  have hsub : Icc K T ⊆ Ico K R := fun x hx => ⟨hx.1,hx.2.trans_lt hTR⟩
  have hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x := by
    intro x hx
    simpa only [← (hvalues ⟨x,hsub hx⟩).2] using (hjets ⟨x,hsub hx⟩).1.mono hsub
  have hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp
      ((Γ₀ x^2-(β:ℝ)-1/(4*(R-x)^2))*d x) (Icc K T) x := by
    intro x hx
    simpa only [← (hvalues ⟨x,hsub hx⟩).1] using (hjets ⟨x,hsub hx⟩).2.mono hsub
  have hdK : d K = 1 := (hvalues ⟨K,le_rfl,hKT.trans hTR⟩).1.trans hDK
  have hpos : ∀ x ∈ Icc K T, 0 < d x := fun x hx => (hreg ⟨x,hsub hx⟩).1
  have hjet : ∀ x ∈ Icc K T, |dp x| ≤ B*(1+x)*d x := fun x hx =>
    (hreg ⟨x,hsub hx⟩).2.2 (by linarith only [hR2,hquarter,hx.2])
  have hratio' : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s/d x ≤ Real.exp (-a*(s^2-x^2)) :=
    fun x hx s hs hxs => hratio ⟨x,hsub hx⟩ ⟨s,hsub hs⟩ hxs
  have hratioWeak : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s/d x ≤ Real.exp (-(4*c)*(s^2-x^2)) := by
    intro x hx s hs hxs
    apply (hratio' x hx s hs hxs).trans
    apply Real.exp_le_exp.mpr
    have hdiff : 0 ≤ s^2-x^2 := sub_nonneg.mpr
      (pow_le_pow_left₀ (by linarith only [hK1,hx.1]) hxs 2)
    exact mul_le_mul_of_nonneg_right (by linarith only [hca,hc]) hdiff
  obtain ⟨S,Shat,M,hS,hShat,hM,hoperators⟩ := hgreen K T R
    (fun x => Γ₀ x^2-(β:ℝ)-1/(4*(R-x)^2)) d dp hKT hTR hK1 hhalf
    hd hdp hpos hratioWeak hjet
  have hdbound : ∀ x ∈ Icc K T, |d x| ≤ Real.exp (-a*(x^2-K^2)) := by
    intro x hx
    simpa only [hdK,div_one,abs_of_pos (hpos x hx)] using
      hratio' K ⟨le_rfl,hKT.le⟩ x hx hx.1
  obtain ⟨v,hv,_⟩ := exists_finite_homogeneous (p := p) hK1 hKT hhalf hp hB.le hd
    (fun x hx => (hdp x hx).continuousWithinAt) hdbound
    (fun x hx => by simpa only [abs_of_pos (hpos x hx)] using hjet x hx)
  have hGc : ContinuousOn Γ₀ (Icc K T) := fun x hx =>
    (EmptyCore.gauge_hasDerivAt (n:ℝ) R x
      (sub_pos.mpr (hx.2.trans_lt hTR)).ne').continuousAt.continuousWithinAt
  let G : C(Icc K T,ℝ) := ⟨fun x => Γ₀ x,hGc.domRestrict⟩
  have hGbound : ∀ x : Icc K T, |G x| ≤ 6*(1+(x:ℝ)) :=
    (hbackground β hβ n hnB U hU hmin).2 K T hK1 hKT hquarter
  have hphyseq := physical_core_jets_within_equations hn1 hU hmin hKT hTR Z.1 Z.2 G
    (fun _ => rfl) hZ
  have hφ : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity Z.1))
      (velocity Z.1 x/(R-x)+((G x+value Z.2 x)^2-(β:ℝ))*value Z.1 x+
        (β:ℝ)*(value Z.1 x)^3) (Icc K T) (x:ℝ) := by
    intro x
    apply (hphyseq x).1.congr_deriv
    rw [scalarSourceMap_apply]
    dsimp only [scalarSource]
    ring
  have hH : ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT.le (velocity Z.2))
      (velocity Z.2 x/(R-x)+value Z.2 x/(R-x)^2+
        2*(G x+value Z.2 x)*(value Z.1 x)^2) (Icc K T) (x:ℝ) :=
    fun x => by simpa only [magneticSourceMap_apply,magneticSource] using (hphyseq x).2
  have hlogsq : 8/cE ≤ Clog^2 := (Real.sqrt_le_iff.mp
    (show Real.sqrt (8/cE) ≤ Clog by
      linarith only [(le_max_right ClE (1+Real.sqrt (8/cE))).trans hClog])).2
  have hlogcoef : 1 ≤ (cE/8)*Clog^2 := by
    have h := (div_le_iff₀ hcE).mp hlogsq
    nlinarith only [h]
  have hlog : Real.log R ≤ (cE/8)*T^2 := by
    have hlog0 : 0 ≤ Real.log R := Real.log_nonneg (by linarith only [hR2])
    have hsqrt := Real.sq_sqrt hlog0
    change Real.log R ≤ (cE/8)*(Clog*Real.sqrt (Real.log R))^2
    rw [mul_pow,hsqrt]
    nlinarith only [mul_le_mul_of_nonneg_right hlogcoef hlog0]
  let t : Icc K T := ⟨T,hKT.le,le_rfl⟩
  let tr : Ico K R := ⟨T,hKT.le,hTR⟩
  have hΦ : HasDerivAt Φ (deriv Φ T) T :=
    ((physical_core_contDiffAt hn1 hU hmin hTR).1.differentiableAt (by norm_num)).hasDerivAt
  have hΨ : deriv (fun η => Real.sqrt (R-η)*Φ η) T =
      Real.sqrt (R-T)*deriv Φ T-Φ T/(2*Real.sqrt (R-T)) :=
    (hasDerivWithinAt_univ.mp (ScalarSquareRootConjugation.hasDerivWithinAt_sqrt_mul
      hTR (s := univ) hΦ.hasDerivWithinAt)).deriv
  have hQs : |(Real.sqrt (R-T)*value Z.1 t)*dp T-
      (Real.sqrt (R-T)*velocity Z.1 t-value Z.1 t/(2*Real.sqrt (R-T)))*d T|/
      (|d T|+|dp T|/(1+T)) ≤ CE*Real.exp (-cE*T^2) := by
    rw [(hZ t).1,(hZ t).2.1,(hvalues tr).1,(hvalues tr).2]
    have h := hendata.2
    change |(Real.sqrt (R-T)*Φ T)*E tr-
      deriv (fun η => Real.sqrt (R-η)*Φ η) T*D tr| /
      (|D tr|+(1+T)⁻¹*|E tr|) ≤ CE*Real.exp (-cE*T^2) at h
    rw [hΨ] at h
    rw [div_eq_mul_inv (|E tr|) (1+T),mul_comm (|E tr|)]
    exact h
  have hQg : |value Z.2 t|+|velocity Z.2 t|/(1+T) ≤ CE*Real.exp (-cE*T^2) := by
    rw [(hZ t).2.2.1,(hZ t).2.2.2]
    rw [div_eq_mul_inv (|deriv H T|) (1+T),mul_comm (|deriv H T|)]
    exact hendata.1
  have hWψ' : (Real.sqrt (R-T)*value ψ t)*dp T-
      (Real.sqrt (R-T)*velocity ψ t-value ψ t/(2*Real.sqrt (R-T)))*d T=0 := by
    rw [(hvalues tr).1,(hvalues tr).2]
    exact hWψ
  have hbound := boundary_pair_gaussian_norm_bound hKT hTR hd hdp hdK hpos
    v hv S Shat hS hShat M hM G (fun _ => rfl) Z.1 Z.2 ψ k hφ hψ hH hk
    ((hZ ⟨K,le_rfl,hKT.le⟩).1.trans hleft.symm) hWψ' hkT hkpT
    hK1 hhalf hR2 hp hc ha hB.le hε.le
    (by rw [abs_of_pos β.property.1]; exact β.property.2.le) hL.le hcE.le hCE.le
    hcut' hlarge hwindow hcE' hlog hratio' hjet hGbound
    (fun F => (hoperators p hp hcut F).1) (fun F => (hoperators p hp hcut F).2)
    hZball hchartball hQs hQg
  change IntervalGaussian.jetNorm hK' c p (Z.1-ψ)+
    IntervalGaussian.jetNorm hK' c p (Z.2-k) ≤ C*Real.exp (-(cE/2)*T^2) at hbound
  intro x
  have hweight : IntervalGaussian.weight hK' c p x ≤ (1+K)^p :=
    gaussian_weight_le hc hK1 hcut' x.property.1
  have hpoint := add_le_add
    (IntervalGaussian.pointwise_sum_le (c := c) (p := p) hK' (Z.1-ψ) x)
    (IntervalGaussian.pointwise_sum_le (c := c) (p := p) hK' (Z.2-k) x)
  have hprod := mul_le_mul hbound hweight (IntervalGaussian.weight_pos hK' c p x).le
    (mul_nonneg hC.le (Real.exp_pos _).le)
  have htotal : (|value Z.1 x-value ψ x|+(1+(x:ℝ))⁻¹*|velocity Z.1 x-velocity ψ x|)+
      (|value Z.2 x-value k x|+(1+(x:ℝ))⁻¹*|velocity Z.2 x-velocity k x|) ≤
      (C*(1+K)^p)*Real.exp (-(cE/2)*T^2) := by
    calc
      _ ≤ IntervalGaussian.jetNorm hK' c p (Z.1-ψ)*IntervalGaussian.weight hK' c p x+
          IntervalGaussian.jetNorm hK' c p (Z.2-k)*IntervalGaussian.weight hK' c p x := hpoint
      _ = (IntervalGaussian.jetNorm hK' c p (Z.1-ψ)+
          IntervalGaussian.jetNorm hK' c p (Z.2-k))*IntervalGaussian.weight hK' c p x := by rw [add_mul]
      _ ≤ (C*Real.exp (-(cE/2)*T^2))*(1+K)^p := hprod
      _ = _ := by ring
  rw [(hZ x).1,(hZ x).2.1,(hZ x).2.2.1,(hZ x).2.2.2] at htotal
  have hinv : 0 ≤ (1+(x:ℝ))⁻¹ := inv_nonneg.mpr (by linarith only [hK1,x.property.1])
  exact ⟨(le_add_of_nonneg_right (add_nonneg (abs_nonneg _)
      (mul_nonneg hinv (abs_nonneg _)))).trans htotal,
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _)
      (mul_nonneg hinv (abs_nonneg _)))).trans htotal⟩

end GiantVortex.RadialCore
end
