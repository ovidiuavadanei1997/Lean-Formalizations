module

public import GiantVortex.ActualCommonChartFrames
public import GiantVortex.HalfLineIntegralChartDerivative
public import GiantVortex.NonlinearLeftCommonConstants
public import GiantVortex.FiniteQuantitativeChartRegularity
public import GiantVortex.HalfLineIntegralChartRegularity
public import GiantVortex.FiniteGaussianHomogeneous
public import GiantVortex.ContinuousIntervalMagneticWeightedBound
public import GiantVortex.RadialUniformMagneticSlope
public import GiantVortex.EmptyCoreHalfWindowBounds

/-! Actual common-weight differentiated charts, retaining every scalar frame,
finite chart, characterization and comparison field from one common producer. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ActualCommonDerivativeFrames
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus NonlinearLeft

set_option backward.isDefEq.respectTransparency false in
theorem exists_uniform_differentiable_chart_estimates (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) (p₀ : ℝ) (hp₀ : 0 ≤ p₀) :
    ∃ c Clog₀ Csame Bframe L : ℝ,
      0 < c ∧ (∀ β ∈ J, c < Real.sqrt (β:ℝ)/2) ∧ 0 < Clog₀ ∧
      0 < Csame ∧ 0 < Bframe ∧ 0 < L ∧ Csame ≤ L ∧
      8*(1/(2*c)+Bframe/(2*c)+(Bframe/(2*c)+1))/c ≤ L ∧ 8/c^2+2/c ≤ L ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∃ hK₀ : 4 ≤ K₀,
      ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      let ha : -1 < K := by linarith only [hK₀,hK]
      let w := HalfLineGaussian.weight ha c p₀
      let dw := HalfLineGaussian.derivativeWeight ha c p₀
      let E := HalfLineC1.Jet K w dw
      let State := WithLp 1 (E × E)
      let r := ε*(1+K)^(-p₀)
      let I := fun β : Ioo (0:ℝ) 4 =>
        {C : ℝ | |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2}
      p₀+2 ≤ c/2*K^2 ∧ 3*(6*L*6*ε+21*L*ε^2) ≤ K ∧
      (∀ β ∈ J, ∀ C ∈ I β, |C| * (4+2*Bframe) ≤ ε/3) ∧
      ∀ Clog : ℝ, Clog₀ ≤ Clog →
      ∃ Ccmp : ℝ, 0 < Ccmp ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
      ∃ dm dmp : ℝ → ℝ,
        dm K = 1 ∧ Tendsto dm atTop (𝓝 0) ∧
        (∀ x ∈ Ici K, 0 < dm x ∧ HasDerivAt dm (dmp x) x ∧
          HasDerivAt dmp (((β : ℝ)*x^2-β)*dm x) x) ∧
        (∀ x ∈ Ici K, |dmp x| ≤ Bframe * (1 + x) * dm x) ∧
        (∀ x ∈ Ici K, ∀ s ∈ Ici x,
          dm s / dm x ≤ Real.exp (-(4*c)*(s^2-x^2))) ∧
        (let G : C(Ici K,ℝ) := ⟨fun x => Real.sqrt (β:ℝ)*(x:ℝ),
           continuous_const.mul continuous_subtype_val⟩
         let Eqn := fun C (z : State) => ∀ x,
           HalfLineC1.value z.fst x = C*dm x +
             ScalarHalfLine.response dm (companion dm K)
               (HalfLineC1.extend (NonlinearLeft.scalarSourceMap β G
                 (HalfLineC1.value z.fst) (HalfLineC1.value z.snd))) K x ∧
           HalfLineC1.value z.snd x = ∫ t in Ici (x:ℝ), (t-x)*
             HalfLineC1.extend (NonlinearLeft.magneticSourceMap G
               (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) t
         ∃ Z dZ : ℝ → State, ContDiffOn ℝ 1 Z (I β) ∧ ContinuousOn dZ (I β) ∧
           (∀ C ∈ I β, HasDerivWithinAt Z (dZ C) (I β) C ∧
             ‖dZ C‖ ≤ (3/2:ℝ)*(1+Bframe)*(1+K)^(-p₀)) ∧
           ∀ C ∈ I β, ‖Z C‖ ≤ r/2 ∧ Eqn C (Z C) ∧
             ∀ z : State, ‖z‖ ≤ r → Eqn C z → z = Z C) ∧
        ∃ Bmodel : ∀ T : ℝ, K < T → C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
          (∀ T : ℝ, ∀ hKT : K < T, ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
            value (Bmodel T hKT F) x =
              response dm (companion dm K) (IccExtend hKT.le F) K T x) ∧
          (∀ T : ℝ, ∀ hKT : K < T, ∀ F : C(Icc K T, ℝ),
            ∃ v vp : ℝ → ℝ,
              ContinuousOn v (Ici K) ∧ ContinuousOn vp (Ici K) ∧
              (∀ x : Icc K T, v x = value (Bmodel T hKT F) x ∧
                vp x = velocity (Bmodel T hKT F) x) ∧
              (∀ x ∈ Ici K, HasDerivWithinAt v (vp x) (Ici K) x) ∧
              (∀ x ∈ Ico K T, HasDerivWithinAt vp
                (((β : ℝ)*x^2-β)*v x+IccExtend hKT.le F x) (Ico K T) x) ∧
              (∀ x ∈ Ioi T, HasDerivWithinAt vp (((β : ℝ)*x^2-β)*v x) (Ioi T) x) ∧
              v K = 0 ∧ Tendsto v atTop (𝓝 0) ∧
              (∀ u up : ℝ → ℝ,
                ContinuousOn u (Ici K) → ContinuousOn up (Ici K) →
                (∀ x ∈ Ici K, HasDerivWithinAt u (up x) (Ici K) x) →
                (∀ x ∈ Ico K T, HasDerivWithinAt up
                  (((β : ℝ)*x^2-β)*u x+IccExtend hKT.le F x) (Ico K T) x) →
                (∀ x ∈ Ioi T, HasDerivWithinAt up (((β : ℝ)*x^2-β)*u x) (Ioi T) x) →
                u K = 0 → Tendsto u atTop (𝓝 0) →
                ∀ x ∈ Ici K, u x = v x ∧ up x = vp x)) ∧
          ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
          ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let Λ := Clog*Real.sqrt (Real.log R)
          let V₀ : ℝ → ℝ := fun x =>
            ((n : ℝ)/(R-x)-n*(R-x)/R^2)^2-(β : ℝ)-1/(4*(R-x)^2)
          K < Λ ∧ 2*Λ < R/2 ∧
          ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ), ∃ d dp : ℝ → ℝ,
            D ⟨K, le_rfl, hKR⟩ = 1 ∧
            (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
            (∀ x : Ico K R, 0 < D x) ∧
            (∀ x : Ico K R,
              HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
              HasDerivWithinAt dp (V₀ x*D x) (Ico K R) (x : ℝ)) ∧
            (∃ z : ℝ, 0 < z ∧ Tendsto
              (fun x : Ico K R => D x/(R-x)^((n : ℝ)+1/2))
              (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 z)) ∧
            (∀ x : Ico K R, (x : ℝ) ≤ R/2 → |dp x| ≤ Bframe*(1+(x : ℝ))*d x) ∧
            (∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
              d y/d x ≤ Real.exp (-(4*c)*((y : ℝ)^2-(x : ℝ)^2))) ∧
            ∀ T : ℝ, ∀ hKT : K < T, T ≤ Λ →
            ∃ S Shat : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
              (∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
                value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x) ∧
              (∀ F : C(Icc K T, ℝ),
                (∀ x : Icc K T, value (S F) x = ∫ s in K..T,
                  (if (x : ℝ) ≤ s then -(companion d K x)*d s else -d x*companion d K s)*
                    IccExtend hKT.le F s) ∧
                (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity (S F) x) ∧
                  ∀ x : Icc K T, HasDerivWithinAt g
                    (V₀ x*value (S F) x+F x) (Icc K T) (x : ℝ)) ∧
                value (S F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧
                (value (S F) ⟨T, hKT.le, le_rfl⟩*dp T-
                  velocity (S F) ⟨T, hKT.le, le_rfl⟩*d T = 0) ∧
                (∀ z : Jet K T,
                  (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity z x) ∧
                    ∀ x : Icc K T, HasDerivWithinAt g
                      (V₀ x*value z x+F x) (Icc K T) (x : ℝ)) →
                  value z ⟨K, le_rfl, hKT.le⟩ = 0 →
                  (value z ⟨T, hKT.le, le_rfl⟩*dp T-
                    velocity z ⟨T, hKT.le, le_rfl⟩*d T = 0) → z = S F)) ∧
              (∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
                (∀ x : Icc K T, Fhalf x = (R-x)^(1/2 : ℝ)*F x) ∧
                (∀ x : Icc K T,
                  value (Shat F) x = (R-x)^(-1/2 : ℝ)*value (S Fhalf) x)) ∧
              (∀ p : ℝ, p = p₀ ∨ p = p₀+2 → ∀ F : C(Icc K T, ℝ),
                let ha : -1 < K := by linarith only [hK₀, hK]
                IntervalGaussian.jetNorm ha c p (S F)+
                  IntervalGaussian.jetNorm ha c p (Shat F)+
                  IntervalGaussian.jetNorm ha c p (Bmodel T hKT F) ≤
                    Csame/K*IntervalGaussian.sourceNorm ha c p F) ∧
              (∀ F : C(Icc K T, ℝ),
                let ha : -1 < K := by linarith only [hK₀, hK]
                IntervalGaussian.jetNorm ha c (p₀+2) (Shat F-Bmodel T hKT F) ≤
                  Ccmp/R*IntervalGaussian.sourceNorm ha c p₀ F) ∧
              ∃ G : C(Icc K T,ℝ), (∀ x, G x = (n:ℝ)/(R-x)-n*(R-x)/R^2) ∧
              ∃ M : C(Icc K T,ℝ) →ₗ[ℝ] Jet K T,
                (∀ F x, value (M F) x = ∫ s in (x:ℝ)..T,
                  ((s-x)-(s-x)^2/(2*(R-x)))*IccExtend hKT.le F s) ∧
                (∀ q : ℝ, q=p₀ ∨ q=p₀+2 → ∀ F,
                  IntervalGaussian.jetNorm ha c q (M F) ≤ L/K*IntervalGaussian.sourceNorm ha c q F) ∧
                ∃ v : Jet K T,
                  (∀ x, value v x = Real.sqrt (R-K)/Real.sqrt (R-x)*d x) ∧
                  IntervalGaussian.jetNorm ha c p₀ v ≤ (4+2*Bframe)*(1+K)^(-p₀) ∧
                  let X := IntervalGaussian.jetNorm ha c p₀
                  let FinState := WithLp 1 (Jet K T × Jet K T)
                  let Eqn := fun C (z : FinState) =>
                    z.fst = C • v + Shat (NonlinearLeft.scalarSourceMap β G (value z.fst) (value z.snd)) ∧
                    z.snd = M (NonlinearLeft.magneticSourceMap G (value z.fst) (value z.snd))
                  ∃ Zn : ℝ → FinState, ContDiffOn ℝ 1 Zn (I β) ∧ ∀ C ∈ I β,
                    X (Zn C).fst + X (Zn C).snd ≤ r/2 ∧ Eqn C (Zn C) ∧
                    ∀ z : FinState, X z.fst + X z.snd ≤ r → Eqn C z → z = Zn C := by
  obtain ⟨c,Clog₀,Csame,Bframe,L,hc,hcβ,hClog,hCs,hB,hL,hCsL,hLs,hLm,hfamily⟩ :=
    ActualCommonChartFrames.exists_uniform_chart_estimates J hJ hJo p₀ hp₀
  refine ⟨c,Clog₀,Csame,Bframe,L,hc,hcβ,hClog,hCs,hB,hL,hCsL,hLs,hLm,?_⟩
  intro ε hε
  obtain ⟨K₀,hK₀,hKfamily⟩ := hfamily ε hε
  refine ⟨K₀,hK₀,?_⟩
  intro K hK ha w dw E State r I
  obtain ⟨hcutq,hlarge,hphase,hmaps⟩ := hKfamily K hK
  refine ⟨hcutq,hlarge,hphase,?_⟩
  intro Clog hClog
  obtain ⟨Ccmp,hCcmp,N,hN,hβfamily⟩ := hmaps Clog hClog
  refine ⟨Ccmp,hCcmp,N,hN,?_⟩
  intro β hβ
  obtain ⟨dm,dmp,hdmK,hdmlim,hmodel,hjet,hratio,hchart,hrest⟩ := hβfamily β hβ
  refine ⟨dm,dmp,hdmK,hdmlim,hmodel,hjet,hratio,?_,hrest⟩
  intro G Eqn
  obtain ⟨Z,hZs,hZ⟩ := hchart
  have hK1 : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 4).trans (hK₀.trans hK)
  have hcut : p₀ ≤ c/2*K^2 := (by linarith : p₀ ≤ p₀+2).trans hcutq
  have hratio2 : ∀ x ∈ Ici K, ∀ t ∈ Ici x,
      dm t/dm x ≤ Real.exp (-(2*c)*(t^2-x^2)) := fun x hx t ht =>
    (hratio x hx t ht).trans (ScalarMixedGaussianWeightedBound.exp_rate_mono
      (by linarith only [hc] : 2*c ≤ 4*c) ((zero_le_one.trans hK1).trans hx) ht)
  have hG : ∀ x, |G x| ≤ 6*(1+(x:ℝ)) := by
    intro x
    have hx : 0 ≤ (x:ℝ) := (zero_le_one.trans hK1).trans x.property
    have hb : Real.sqrt (β:ℝ) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by simpa only [show (2:ℝ)^2=4 by norm_num] using β.property.2.le⟩
    change |Real.sqrt (β:ℝ)*(x:ℝ)| ≤ _
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx)]
    nlinarith only [mul_le_mul_of_nonneg_right hb hx,hx]
  have hph : 0 < (interfaceOrbit β).1 (-K) := ((interfaceOrbit_characterization β).2.1 (-K)).1
  have hI : I β = Icc ((interfaceOrbit β).1 (-K)/2) (3*(interfaceOrbit β).1 (-K)/2) := by
    ext C
    simp only [I,mem_ofPred_eq,abs_le,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hs : UniqueDiffOn ℝ (I β) := by
    rw [hI]
    exact uniqueDiffOn_Icc (by linarith only [hph])
  obtain ⟨dZ,hdZc,hdZ⟩ := exists_derivative_halfLine_integral_chart
    hK1 hc hp₀ hcut hB.le (by norm_num : (0:ℝ) ≤ 6)
    ((abs_of_pos β.property.1).trans_le β.property.2.le) hε hL.le hLs hLm hlarge
    (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
    (fun x hx => (hmodel x hx).2.2.hasDerivWithinAt)
    hdmK (fun x hx => (hmodel x hx).1) hratio2 hjet G hG hs Z hZs
    (fun C hC => ⟨(hZ C hC).1,(hZ C hC).2.1⟩)
  exact ⟨Z,dZ,hZs,hdZc,hdZ,hZ⟩

end GiantVortex.ActualCommonDerivativeFrames
end
