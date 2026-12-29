module

public import GiantVortex.ActualNonlinearLeftBallContraction
public import GiantVortex.HalfLineIntegralFixedPoint
public import GiantVortex.FiniteIntegralFixedPoint
public import GiantVortex.HalfLineFrameCongruence

/-! Actual original-ball fixed points. The limiting problem is selected at the
fixed baseline Clog₀, before the varying finite logarithmic window. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

theorem exists_actual_common_integral_fixedPoints (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) {p : ℝ} (hp : 0 ≤ p) :
    ∃ c Clog₀ : ℝ, 0 < c ∧ (∀ β ∈ J, c < Real.sqrt (β:ℝ)/2) ∧ 0 < Clog₀ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀,
      ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      let ha : -1 < K := by linarith only [hK₀, hK]
      let w := HalfLineGaussian.weight ha c p
      let dw := HalfLineGaussian.derivativeWeight ha c p
      let E := HalfLineC1.Jet K w dw
      let r := ε*(1+K)^(-p)
      (∀ β : Ioo (0 : ℝ) 4, β ∈ J →
        let Glim : C(Ici K, ℝ) := ⟨fun x => Real.sqrt (β:ℝ)*(x:ℝ),
          continuous_const.mul continuous_subtype_val⟩
        let Fs := fun φ h : E => HalfLineC1.extend
          (scalarSourceMap β Glim (HalfLineC1.value φ) (HalfLineC1.value h))
        let Fm := fun φ h : E => HalfLineC1.extend
          (magneticSourceMap Glim (HalfLineC1.value φ) (HalfLineC1.value h))
        ∃ dm dmp : ℝ → ℝ, dm K = 1 ∧ Tendsto dm atTop (𝓝 0) ∧
          (∀ x ∈ Ici K, 0 < dm x ∧ HasDerivAt dm (dmp x) x ∧
            HasDerivAt dmp (((β:ℝ)*x^2-β)*dm x) x) ∧
          ∀ C : ℝ, |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2 →
          ∃! z : E × E, ‖z.1‖+‖z.2‖ ≤ r ∧ ∀ x : Ici K,
            HalfLineC1.value z.1 x = C*dm x+
              ScalarHalfLine.response dm (companion dm K) (Fs z.1 z.2) K x ∧
            HalfLineC1.value z.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm z.1 z.2 s) ∧
      (∀ Clog : ℝ, Clog₀ ≤ Clog → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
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
            ∃ v : IntervalC1.Jet K Λ,
              (∀ x, IntervalC1.value v x = Real.sqrt (R-K)/Real.sqrt (R-x)*d x) ∧
              ∀ C : ℝ, |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2 →
              ∃! z : IntervalC1.Jet K Λ × IntervalC1.Jet K Λ,
                IntervalGaussian.jetNorm ha c p z.1+IntervalGaussian.jetNorm ha c p z.2 ≤ r ∧
                z.1 = C • v+Shat (scalarSourceMap β G (IntervalC1.value z.1) (IntervalC1.value z.2)) ∧
                z.2 = M (magneticSourceMap G (IntervalC1.value z.1) (IntervalC1.value z.2))) := by
  obtain ⟨c, Clog₀, L, hc, hcβ, hClog₀, _hL, hfamily⟩ :=
    exists_actual_common_ball_contraction J hJ hJo hp
  refine ⟨c, Clog₀, hc, hcβ, hClog₀, fun ε hε => ?_⟩
  obtain ⟨K₀, hK₀, hKfamily⟩ := hfamily ε hε
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  intro ha w dw E r
  have hr : 0 ≤ r := mul_nonneg hε.le (Real.rpow_nonneg
    (by linarith only [hK₀, hK] : 0 ≤ 1+K) _)
  constructor
  · obtain ⟨_N, _hN, hlim⟩ := hKfamily K hK Clog₀ le_rfl
    intro β hβ Glim Fs Fm
    obtain ⟨dm, dmp, hdmK, hdmlim, hmodel, hresponse, hLip, ⟨v, hv, hball⟩, _hfinite⟩ := hlim β hβ
    refine ⟨dm, dmp, hdmK, hdmlim, hmodel, fun C hC => ?_⟩
    exact existsUnique_halfLine_integral_fixedPoint
      (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
      (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
      hr dm (fun φ h => Fs φ h) (fun φ h => Fm φ h) v hv hresponse (hball C hC) (hLip (C • v))
  · intro Clog hClog
    obtain ⟨N, hN, hfinite⟩ := hKfamily K hK Clog hClog
    refine ⟨N, hN, fun β hβ n hn U hU hmin => ?_⟩
    intro R Λ Γ₀ V₀
    obtain ⟨_dm, _dmp, _hdmK, _hdmlim, _hmodel, _hresponse, _hLip, _hball, hradial⟩ :=
      hfinite β hβ
    obtain ⟨hKL, hLR, D, Dp, d, dp, hDK, hvalues, hjets, hFrob, G, hG,
      S, Shat, M, hS, hShat, hM, _hbound, ⟨v, hv, hball⟩, hLip⟩ :=
      hradial n hn U hU hmin
    refine ⟨hKL, hLR, D, Dp, d, dp, hDK, hvalues, hjets, hFrob,
      G, hG, S, Shat, M, hS, hShat, hM, v, hv, fun C hC => ?_⟩
    exact existsUnique_finite_integral_fixedPoint hKL ha hr G v Shat M
      (hball C hC) (hLip (C • v))

end GiantVortex.NonlinearLeft
end
