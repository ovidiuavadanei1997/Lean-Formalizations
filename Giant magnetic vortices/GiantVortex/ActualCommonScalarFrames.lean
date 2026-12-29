module

public import GiantVortex.ActualScalarComparisonInputs
public import GiantVortex.WeberHalfLineScalarInverse
public import GiantVortex.ScalarMixedComparison
import GiantVortex.EmptyCoreCoefficientCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common scalar frame for the finite and noncompact inverses. This retains
its Gaussian ratio and logarithmic-derivative bound, with the same exponent as
the finite estimates. The proof is the existing manuscript comparison construction;
no change to an installed certificate is needed. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ActualCommonScalarFrames
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

/-- The actual scalar families satisfy the same-weight bounds and inverse-radius
comparison on every cutoff in the logarithmic window. -/
theorem exists_uniform_estimates (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) (p₀ : ℝ) (hp₀ : 0 ≤ p₀) :
    ∃ c : ℝ, 0 < c ∧ (∀ β ∈ J, c < Real.sqrt (β : ℝ)/2) ∧
      ∃ K₀ : ℝ, ∃ hK₀ : 4 ≤ K₀, ∃ Clog₀ : ℝ, 0 < Clog₀ ∧
      ∃ Csame Bframe : ℝ, 0 < Csame ∧ 0 < Bframe ∧
      ∀ K : ℝ, ∀ hK : K₀ ≤ K, ∀ Clog : ℝ, Clog₀ ≤ Clog →
      ∃ Ccmp : ℝ, 0 < Ccmp ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
      ∃ dm dmp : ℝ → ℝ,
        dm K = 1 ∧ Tendsto dm atTop (𝓝 0) ∧
        (∀ x ∈ Ici K, 0 < dm x ∧ HasDerivAt dm (dmp x) x ∧
          HasDerivAt dmp (((β : ℝ)*x^2-β)*dm x) x) ∧
        (∀ x ∈ Ici K, |dmp x| ≤ Bframe * (1 + x) * dm x) ∧
        (∀ x ∈ Ici K, ∀ s ∈ Ici x,
          dm s / dm x ≤ Real.exp (-(4*c)*(s^2-x^2))) ∧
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
                  Ccmp/R*IntervalGaussian.sourceNorm ha c p₀ F) := by
  obtain ⟨c, hc, l, hl, B, hB, A, hA, Q, hQ, hcβ, Kbase, hKbase,
    Clog₀, hClog₀, hinputs⟩ := ActualScalarComparisonInputs.exists_comparison_inputs J hJ hJo
  let K₀ := max Kbase (Real.sqrt ((p₀+2)/c))
  have hK₀ : 4 ≤ K₀ := hKbase.trans (le_max_left _ _)
  let D0 := 1/(2*c)
  let D1 := B/(2*c)+1
  let H := 4*D0*(D0+D1)/c
  let L := 8*(D0+B/(2*c)+D1)/c
  let Jker := 1/(4*c)+B/(4*c)+(B/(4*c)+1)
  have hD0 : 0 < D0 := by dsimp only [D0]; positivity
  have hD1 : 0 < D1 := by dsimp only [D1]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hJker : 0 < Jker := by dsimp only [Jker]; positivity
  have hClogpos : 0 < Clog₀ := (by positivity : 0 < 1+1/l).trans_le hClog₀
  refine ⟨c, hc, hcβ, K₀, hK₀, Clog₀, hClogpos, 2*L+32*Jker/c, B,
    by positivity, hB, ?_⟩
  intro K hK Clog hClog
  have hK1 : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 4).trans (hK₀.trans hK)
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hcut : p₀+2 ≤ c*K^2 := by
    have hs : Real.sqrt ((p₀+2)/c) ≤ K := (le_max_right _ _).trans hK
    have hh := (div_le_iff₀ hc).mp (Real.sqrt_le_iff.mp hs).2
    simpa only [mul_comm] using hh
  let Ccmp := 1+(8*(Jker/c+2*Jker)/(c*K)+(L/K)*A*(L/K+H*Q)+H*Q)
  have hCcmp : 0 < Ccmp := by dsimp only [Ccmp]; positivity
  obtain ⟨N, hN, hfamily⟩ := hinputs Clog hClog K ((le_max_left _ _).trans hK)
  refine ⟨Ccmp, hCcmp, N, hN, ?_⟩
  intro β hβ
  obtain ⟨dm, dmp, _hdmc, _hdmpc, hdmK, hdmlim, hmodel, hmratio, hradial⟩ := hfamily β hβ
  have hmodels := fun (T : ℝ) (hKT : K < T) =>
    WeberHalfLineScalarInverse.exists_inverse_of_decaying_model β.property.1 hKT dm dmp
      (fun x hx => ⟨(hmodel x hx).2.1, (hmodel x hx).2.2.1⟩)
      (fun x hx => (hmodel x hx).1) hdmlim
  choose Bmodel hBvalues hBcharacterization using hmodels
  refine ⟨dm, dmp, hdmK, hdmlim,
    fun x hx => ⟨(hmodel x hx).1, (hmodel x hx).2.1, (hmodel x hx).2.2.1⟩,
    fun x hx => (hmodel x hx).2.2.2.2, hmratio,
    Bmodel, fun T hKT F x => (hBvalues T hKT F x).1, hBcharacterization, ?_⟩
  intro n hn U hU hmin R Λ V₀
  obtain ⟨hR2, hKL, hwindow, hKR, D, E, d, dp, hDK, hvalues, hjets, hFrob,
    hregular, hratio, _hnormalized, hcoefficient, hslope, _hsmallnum, hsmall⟩ :=
      hradial n hn U hU hmin
  have hpositive : ∀ x : Ico K R, 0 < D x := fun x =>
    (hvalues x).1 ▸ (hregular x).1
  have hfirst : ∀ x : Ico K R, HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) :=
    fun x => (hjets x).1.congr_deriv (hvalues x).2.symm
  refine ⟨hKL, hwindow, hKR, D, E, d, dp, hDK, hvalues, hpositive,
    fun x => ⟨hfirst x, (hjets x).2⟩, hFrob,
    fun x hx => (hregular x).2.2 hx, hratio, ?_⟩
  intro T hKT hTL
  have hTR : T < R := by linarith only [hKT, hK1, hTL, hwindow]
  have hhalf : 2*T ≤ R := by linarith only [hKT, hK1, hTL, hwindow]
  have hsub : Icc K T ⊆ Ico K R := fun _ hx => ⟨hx.1, hx.2.trans_lt hTR⟩
  have hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x :=
    fun x hx => (hfirst ⟨x, hsub hx⟩).mono hsub
  have hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V₀ x*d x) (Icc K T) x :=
    fun x hx => (((hjets ⟨x, hsub hx⟩).2).mono hsub).congr_deriv
      (congrArg (fun v => V₀ x*v) (hvalues ⟨x, hsub hx⟩).1.symm)
  have hpos : ∀ x ∈ Icc K T, 0 < d x := fun x hx => (hregular ⟨x, hsub hx⟩).1
  have hne : ∀ x ∈ Icc K T, d x ≠ 0 := fun x hx => (hpos x hx).ne'
  obtain ⟨S, hS⟩ := ContinuousIntervalMixedInverse.exists_literalOperator hKT
    (fun x hx => (hd x hx).continuousWithinAt) (fun x hx => (hdp x hx).continuousWithinAt)
    (continuousOn_companion hd hne) (continuousOn_companionJet hd hdp hne)
    hd (fun _x hx => hasDerivWithinAt_companion hd hne hx)
  have hSvalues : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x :=
    fun F => (hS F).1
  have hScharacterization := ScalarMixedInverseCharacterization.of_literal_formula
    hKT hd hdp hpos S hSvalues
  have hVc : ContinuousOn V₀ (Icc K T) := fun x hx =>
    (EmptyCore.potential_hasDerivAt (n : ℝ) R (β : ℝ) x
      (sub_pos.mpr (hx.2.trans_lt hTR)).ne').continuousAt.continuousWithinAt
  have hDc : ContinuousOn (fun x : ℝ => V₀ x-((β : ℝ)*x^2-β)) (Icc K T) :=
    hVc.sub (((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).continuousOn)
  let Dc : C(Icc K T, ℝ) := ⟨fun x => V₀ x-((β : ℝ)*(x : ℝ)^2-β),
    continuousOn_iff_continuous_domRestrict.mp hDc⟩
  have hΛpos : 0 < Λ := hKpos.trans hKL
  obtain ⟨Shat, hShat, hsame, hcomparison⟩ :=
    ScalarMixedComparison.exists_comparison hKT hK1 hhalf
      ((by norm_num : (1 : ℝ) ≤ 2).trans hR2.le) hc hB.le hA.le hQ.le hp₀ hcut
      hd hdp hpos
      (fun x hx s hs hxs => hratio ⟨x, hsub hx⟩ ⟨s, hsub hs⟩ hxs)
      (fun x hx => (hregular ⟨x, hsub hx⟩).2.2 (by linarith only [hx.2, hhalf]))
      (fun x hx => (hmodel x hx.1).2.1.hasDerivWithinAt)
      (fun x hx => (hmodel x hx.1).2.2.1.hasDerivWithinAt)
      (fun x hx => (hmodel x hx.1).1)
      (fun x hx s _hs hxs => hmratio x hx.1 s hxs)
      (fun x hx => (hmodel x hx.1).2.2.2.2)
      S (Bmodel T hKT) hSvalues (fun F x => (hBvalues T hKT F x).1)
      Dc (fun _ => rfl)
      (fun x => hcoefficient x ⟨x.property.1,
        (x.property.2.trans hTL).trans (by linarith only [hΛpos])⟩)
      rfl (hslope T ⟨hKT.le, hTL⟩) (hsmall T ⟨hKT.le, hTL⟩)
  refine ⟨S, Shat, hSvalues, fun F => (hScharacterization F).2, hShat, ?_, hcomparison⟩
  intro p hp F
  rcases hp with hp | hp
  · subst p
    exact hsame p₀ hp₀ (by linarith only [hcut]) F
  · subst p
    exact hsame (p₀+2) (by linarith only [hp₀]) hcut F

end GiantVortex.ActualCommonScalarFrames
end
