module

public import GiantVortex.ActualCommonScalarFrames
public import GiantVortex.HalfLineNonlinearContraction
public import GiantVortex.FiniteNonlinearLeftContraction
public import GiantVortex.NonlinearLeftRadius
public import GiantVortex.ContinuousIntervalMagneticWeightedBound
public import GiantVortex.RadialUniformMagneticSlope
public import GiantVortex.EmptyCoreHalfWindowBounds

/-! One Gaussian weight for both actual left problems and their nonlinear
one-third contraction on the original polynomially scaled ball. The homogeneous
term is arbitrary here, so the estimate applies to every boundary parameter.
Ball invariance and identification with the ODE solution class are separate. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

theorem exists_actual_common_contraction (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) {p : ℝ} (hp : 0 ≤ p) :
    ∃ c Clog₀ L : ℝ, 0 < c ∧ 0 < Clog₀ ∧ 0 < L ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀,
      ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      let ha : -1 < K := by linarith only [hK₀, hK]
      let w := HalfLineGaussian.weight ha c p
      let dw := HalfLineGaussian.derivativeWeight ha c p
      let E := HalfLineC1.Jet K w dw
      let r := ε*(1+K)^(-p)
      ∀ Clog : ℝ, Clog₀ ≤ Clog → ∃ N : ℕ, ∃ hN : 2 ≤ N,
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
        (∀ φ h : E, ∃! z : E × E, ∀ x : Ici K,
          HalfLineC1.value z.1 x = ScalarHalfLine.response dm (companion dm K) (Fs φ h) K x ∧
          HalfLineC1.value z.2 x = ∫ s in Ici (x : ℝ), (s-x)*Fm φ h s) ∧
        (∀ v φ h ψ k : E, ∀ z u : E × E, ‖φ‖+‖h‖ ≤ r → ‖ψ‖+‖k‖ ≤ r →
          (∀ x : Ici K, HalfLineC1.value z.1 x = ScalarHalfLine.response dm (companion dm K) (Fs φ h) K x ∧
            HalfLineC1.value z.2 x = ∫ s in Ici (x : ℝ), (s-x)*Fm φ h s) →
          (∀ x : Ici K, HalfLineC1.value u.1 x = ScalarHalfLine.response dm (companion dm K) (Fs ψ k) K x ∧
            HalfLineC1.value u.2 x = ∫ s in Ici (x : ℝ), (s-x)*Fm ψ k s) →
          ‖(v+z.1)-(v+u.1)‖+‖z.2-u.2‖ ≤ (1/3 : ℝ)*(‖φ-ψ‖+‖h-k‖)) ∧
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
            (let X := IntervalGaussian.jetNorm ha c p
             let Y := IntervalGaussian.sourceNorm ha c p
             (∀ F, X (Shat F) ≤ L/K*Y F ∧ X (M F) ≤ L/K*Y F) ∧
             ∀ v φ h ψ k : IntervalC1.Jet K Λ, X φ+X h ≤ r → X ψ+X k ≤ r →
               X ((v+Shat (scalarSourceMap β G (IntervalC1.value φ) (IntervalC1.value h)))-
                 (v+Shat (scalarSourceMap β G (IntervalC1.value ψ) (IntervalC1.value k)))) +
               X (M (magneticSourceMap G (IntervalC1.value φ) (IntervalC1.value h))-
                 M (magneticSourceMap G (IntervalC1.value ψ) (IntervalC1.value k))) ≤
               (1/3 : ℝ)*(X (φ-ψ)+X (h-k))) := by
  obtain ⟨c, hc, _hcβ, Kbase, hKbase, Clog₀, hClog₀, Cs, B, hCs, hB, hfamily⟩ :=
    ActualCommonScalarFrames.exists_uniform_estimates J hJ hJo p hp
  let L := max Cs (max (8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c) (8/c^2+2/c))
  refine ⟨c, Clog₀, L, hc, hClog₀, hCs.trans_le (le_max_left _ _), fun ε hε => ?_⟩
  refine ⟨max Kbase (max (Real.sqrt (2*p/c)) (3*(6*L*6*ε+21*L*ε^2))),
    (by linarith only [hKbase, le_max_left Kbase (max (Real.sqrt (2*p/c)) (3*(6*L*6*ε+21*L*ε^2)))]), ?_⟩
  intro K hK ha w dw E r Clog hClog
  have hK1 : 1 ≤ K := (by linarith only [hKbase] : 1 ≤ Kbase).trans ((le_max_left _ _).trans hK)
  have hcut : p ≤ c/2*K^2 := by
    have hsqrt : Real.sqrt (2*p/c) ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
    nlinarith only [(div_le_iff₀ hc).mp (Real.sqrt_le_iff.mp hsqrt).2]
  have hsmall : 6*L*6*(1+K)^p*r/K+21*L*((1+K)^p)^2*r^2/K^2 ≤ 1/3 :=
    (radius_coefficient hK1).trans_le (contraction_coefficient_le_third hK1
      (hCs.le.trans (le_max_left _ _)) (((le_max_right _ _).trans (le_max_right _ _)).trans hK))
  obtain ⟨_Ccmp, _hCcmp, Nf, hNf, hf⟩ := hfamily K ((le_max_left _ _).trans hK) Clog hClog
  obtain ⟨Ns, _hNs, hslope⟩ := RadialCompactness.exists_uniform_magnetic_slope_cutoff J hJ 1 zero_lt_one
  refine ⟨max Nf Ns, hNf.trans (le_max_left _ _), fun β hβ => ?_⟩
  intro Glim Fs Fm
  obtain ⟨dm, dmp, hdmK, hdmlim, hmodel, hjet, hratio, Bmodel, _hBvalues, _hBchar, hradial⟩ := hf β hβ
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
  refine ⟨dm, dmp, hdmK, hdmlim, hmodel,
    existsUnique_halfLine_response hK1 hc hp hcut hB.le (by norm_num) hparam.1
      (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
      (fun x hx => (hmodel x hx).2.2.hasDerivWithinAt) hdmK
      (fun x hx => (hmodel x hx).1) hratio2 hjet Glim hGlim, ?_, ?_⟩
  · exact fun v φ h ψ k z u hball hball' hz hu =>
      (halfLine_map_sub_bound (L := L) hK1 hc hp hcut hB.le (by norm_num) hparam.1
        (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
        (fun x hx => (hmodel x hx).2.2.hasDerivWithinAt) hdmK
        (fun x hx => (hmodel x hx).1) hratio2 hjet (by dsimp only [r]; positivity)
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) Glim hGlim
        v φ h ψ k z u hball hball' hz hu).trans
          (mul_le_mul_of_nonneg_right hsmall (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  · intro n hn U hU hmin R Λ Γ₀ V₀
    obtain ⟨hKL, hwindow, hKR, D, Dp, d, dp, hDK, hvalues, hpositive, hjets, hFrob, _hregularjet, _hregularratio, hfinite⟩ :=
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
    refine ⟨hKL, hgeometry.1, D, Dp, d, dp, hDK, hvalues,
      fun x => ⟨hpositive x, (hjets x).1, (hjets x).2⟩, hFrob, G, fun _ => rfl,
      S, Shat, M, hS, hShat, ContinuousIntervalGaugeResponse.value_linearMap hKL hgeometry.1, ?_⟩
    intro X Y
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
    exact ⟨fun F => ⟨hShatBound F, hMBound F⟩, fun v φ h ψ k hball hball' =>
      (finite_map_sub_bound hK1 hc (hcut.trans (by nlinarith only [mul_nonneg hc.le (sq_nonneg K)]))
        (by norm_num) (by dsimp only [r]; positivity) hparam.1 (hCs.le.trans (le_max_left _ _))
        G hG Shat M v φ h ψ k hShatBound hMBound hball hball').trans
          (mul_le_mul_of_nonneg_right hsmall (add_nonneg (hXY.1 _) (hXY.1 _)))⟩

end GiantVortex.NonlinearLeft
end
