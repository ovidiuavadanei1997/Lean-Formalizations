module

public import GiantVortex.ActualNonlinearLeftAnalyticContraction
public import GiantVortex.HalfLineIntegralFixedPoint
public import GiantVortex.FiniteIntegralFixedPoint
public import GiantVortex.HalfLineNonlinearBoundaryCharacterization
public import GiantVortex.FiniteNonlinearBoundaryCharacterization

/-! Actual nonlinear left solutions: original-ball existence and unrestricted
uniqueness in the manuscript's ODE/boundary classes. The limiting family
precedes the auxiliary logarithmic-window parameter. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

theorem exists_actual_common_nonlinear_boundary_solutions (J : Set (Ioo (0 : ℝ) 4))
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
        ∀ C : ℝ, |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2 →
        ∃! z : E × E,
          ‖z.1‖+‖z.2‖ ≤ r ∧ HalfLineC1.value z.1 ⟨K,le_rfl⟩ = C ∧
          (∃ v q : ℝ → ℝ,
            (∀ x : Ici K, v x = HalfLineC1.velocity z.1 x ∧
              q x = Real.sqrt (β:ℝ)+HalfLineC1.velocity z.2 x) ∧
            ∀ x : Ici K,
              HasDerivWithinAt v (((Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value z.2 x)^2-β)*
                HalfLineC1.value z.1 x+(β:ℝ)*(HalfLineC1.value z.1 x)^3) (Ici K) (x:ℝ) ∧
              HasDerivWithinAt q (2*(Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value z.2 x)*
                (HalfLineC1.value z.1 x)^2) (Ici K) (x:ℝ)) ∧
          Tendsto (HalfLineC1.value z.1) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
          Tendsto (HalfLineC1.value z.2) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
          Tendsto (HalfLineC1.velocity z.2) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0)) ∧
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
          ∀ C : ℝ, |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2 →
          ∃! z : IntervalC1.Jet K Λ × IntervalC1.Jet K Λ,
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
            IntervalC1.velocity z.2 ⟨Λ,hKL.le,le_rfl⟩ = 0) := by
  obtain ⟨c, Clog₀, L, B, hc, hcβ, hClog₀, _hL, hB, hfamily⟩ :=
    exists_actual_common_analytic_contraction J hJ hJo hp
  refine ⟨c, Clog₀, hc, hcβ, hClog₀, fun ε hε => ?_⟩
  obtain ⟨K₀, hK₀, hKfamily⟩ := hfamily ε hε
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  intro ha w dw E r
  have hK1 : 1 ≤ K := hK₀.trans hK
  have hr : 0 ≤ r := mul_nonneg hε.le (Real.rpow_nonneg
    (by linarith only [hK1] : 0 ≤ 1+K) _)
  obtain ⟨hcut, hmaps⟩ := hKfamily K hK
  constructor
  · obtain ⟨_N, _hN, hlim⟩ := hmaps Clog₀ le_rfl
    intro β hβ C hC
    obtain ⟨dm, dmp, hdmK, hdmlim, hmodel, hjet, hratio, hresponse, hLip, ⟨v, hv, hball⟩, _hfinite⟩ := hlim β hβ
    obtain ⟨z, hz, huniq⟩ := existsUnique_halfLine_integral_fixedPoint
      (fun x => (HalfLineGaussian.weight_pos ha c p x).ne')
      (fun x => (HalfLineGaussian.derivativeWeight_pos ha c p x).ne')
      hr dm _ _ v hv hresponse (hball C hC) (hLip (C • v))
    have hiff := fun φ g => halfLine_integral_iff_nonlinear_boundary (C := C)
      hK1 hc hp hcut hB β.property.1 β.property.2.le
      (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
      (fun x hx => (hmodel x hx).2.2.hasDerivWithinAt)
      hdmK (fun x hx => (hmodel x hx).1) hdmlim hratio hjet φ g
    exact ⟨z, ⟨hz.1, (hiff z.1 z.2).mp hz.2⟩,
      fun u hu => huniq u ⟨hu.1, (hiff u.1 u.2).mpr hu.2⟩⟩
  · intro Clog hClog
    obtain ⟨N, hN, hfinite⟩ := hmaps Clog hClog
    refine ⟨N, hN, fun β hβ n hn U hU hmin => ?_⟩
    intro R Λ Γ₀ V₀
    obtain ⟨_dm, _dmp, _hdmK, _hdmlim, _hmodel, _hjet, _hratio, _hresponse, _hLip, _hball, hradial⟩ :=
      hfinite β hβ
    obtain ⟨hKL, hLR, D, Dp, d, dp, hDK, hvalues, hjets, hFrob, G, hG,
      S, Shat, M, hS, hShat, hM, _hbound, ⟨v, hv, hball⟩, hLip⟩ :=
      hradial n hn U hU hmin
    refine ⟨hKL, hLR, D, Dp, d, dp, hDK, hvalues, hjets, hFrob, fun C hC => ?_⟩
    have hsub : Icc K Λ ⊆ Ico K R := fun x hx => ⟨hx.1, hx.2.trans_lt hLR⟩
    have hd : ∀ x ∈ Icc K Λ, HasDerivWithinAt d (dp x) (Icc K Λ) x :=
      fun x hx => (hjets ⟨x,hsub hx⟩).2.1.mono hsub
    have hdp : ∀ x ∈ Icc K Λ, HasDerivWithinAt dp (V₀ x*d x) (Icc K Λ) x :=
      fun x hx => ((hjets ⟨x,hsub hx⟩).2.2.mono hsub).congr_deriv
        (congrArg (V₀ x*·) (hvalues ⟨x,hsub hx⟩).1.symm)
    have hdK : d K = 1 := (hvalues ⟨K,le_rfl,hKL.trans hLR⟩).1.trans hDK
    have hpos : ∀ x ∈ Icc K Λ, 0 < d x := fun x hx =>
      (hvalues ⟨x,hsub hx⟩).1.symm ▸ (hjets ⟨x,hsub hx⟩).1
    have hiff := fun φ H => finite_integral_iff_nonlinear_boundary (C := C)
      hKL hLR hd hdp hdK hpos G hG v hv S Shat M hS hShat hM φ H
    obtain ⟨z, hz, huniq⟩ := existsUnique_finite_integral_fixedPoint hKL ha hr G v Shat M
      (hball C hC) (hLip (C • v))
    exact ⟨z, ⟨hz.1, (hiff z.1 z.2).mp hz.2⟩,
      fun u hu => huniq u ⟨hu.1, (hiff u.1 u.2).mpr hu.2⟩⟩

end GiantVortex.NonlinearLeft
end
