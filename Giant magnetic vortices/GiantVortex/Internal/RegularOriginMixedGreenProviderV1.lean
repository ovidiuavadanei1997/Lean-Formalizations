module

public import GiantVortex.ActualScalarComparisonInputs
public import GiantVortex.ScalarMixedComparison
public import GiantVortex.WeberHalfLineScalarInverse
public import GiantVortex.ContinuousIntervalMagneticWeightedBound
public import GiantVortex.ScalarMixedKernelGaussianEstimate
public import GiantVortex.ScalarReductionOfOrderIco
public import GiantVortex.MagneticWithinRepresentativeUniqueness
import GiantVortex.EmptyCoreCoefficientCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exact joint scalar/magnetic Green-operator result of Lemma 10.5. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.Internal
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

theorem regular_origin_mixed_green_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ p₀ : ℝ, 0 ≤ p₀ →
        ∃ c : ℝ, 0 < c ∧ (∀ β ∈ J, c < Real.sqrt (β : ℝ) / 2) ∧
          ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∃ Clog₀ : ℝ, 0 < Clog₀ ∧
            ∃ pStar : ℝ, p₀ + 2 ≤ pStar ∧
              ∃ Cbasic Csame₀ CsameStar : ℝ,
                0 < Cbasic ∧ 0 < Csame₀ ∧ 0 < CsameStar ∧
                ∀ K : ℝ, ∀ hK : K₀ ≤ K, ∀ Clog : ℝ, Clog₀ ≤ Clog →
                  ∃ Ccmp : ℝ, 0 < Ccmp ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
                    ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
                      ∃ B Mlim : ∀ T : ℝ, K < T →
                        C(Icc K T, ℝ) →ₗ[ℝ] IntervalC1.Jet K T,
                        (∀ T : ℝ, ∀ hKT : K < T, ∀ F : C(Icc K T, ℝ),
                          ∃ v vp : ℝ → ℝ,
                            ContinuousOn v (Ici K) ∧ ContinuousOn vp (Ici K) ∧
                            (∀ x : Icc K T,
                              v x = IntervalC1.value (B T hKT F) x ∧
                              vp x = IntervalC1.velocity (B T hKT F) x) ∧
                            (∀ x ∈ Ici K, HasDerivWithinAt v (vp x) (Ici K) x) ∧
                            (∀ x ∈ Ico K T, HasDerivWithinAt vp
                              (((β : ℝ) * x ^ 2 - β) * v x + IccExtend hKT.le F x)
                              (Ico K T) x) ∧
                            (∀ x ∈ Ioi T, HasDerivWithinAt vp
                              (((β : ℝ) * x ^ 2 - β) * v x) (Ioi T) x) ∧
                            v K = 0 ∧ Tendsto v atTop (𝓝 0) ∧
                            (∀ u up : ℝ → ℝ,
                              ContinuousOn u (Ici K) → ContinuousOn up (Ici K) →
                              (∀ x ∈ Ici K, HasDerivWithinAt u (up x) (Ici K) x) →
                              (∀ x ∈ Ico K T, HasDerivWithinAt up
                                (((β : ℝ) * x ^ 2 - β) * u x + IccExtend hKT.le F x)
                                (Ico K T) x) →
                              (∀ x ∈ Ioi T, HasDerivWithinAt up
                                (((β : ℝ) * x ^ 2 - β) * u x) (Ioi T) x) →
                              u K = 0 → Tendsto u atTop (𝓝 0) →
                              ∀ x ∈ Ici K, u x = v x ∧ up x = vp x)) ∧
                        (∀ T : ℝ, ∀ hKT : K < T, ∀ F : C(Icc K T, ℝ),
                          ∀ x : Icc K T,
                            IntervalC1.value (Mlim T hKT F) x =
                              ∫ s in (x : ℝ)..T, (s - x) * IccExtend hKT.le F s) ∧
                        (∀ T : ℝ, ∀ hKT : K < T, ∀ F : C(Icc K T, ℝ),
                          ∀ x : Icc K T,
                            IntervalC1.value (Mlim T hKT F) x =
                              ∫ s in Ici (x : ℝ), (s - x) *
                                (if s ≤ T then IccExtend hKT.le F s else 0)) ∧
                        ∀ n : ℕ, ∀ hn : N ≤ n,
                          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
                          ∀ hmin : (∀ V, RadialAdmissible n β V →
                            radialEnergy n β U ≤ radialEnergy n β V),
                            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                            let Λ := Clog * Real.sqrt (Real.log R)
                            let V₀ : ℝ → ℝ := fun η =>
                              ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2) ^ 2 -
                                (β : ℝ) - 1 / (4 * (R - η) ^ 2)
                            K < Λ ∧ 2 * Λ < R - 1 ∧
                            ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ),
                              D ⟨K, le_rfl, hKR⟩ = 1 ∧
                              (∀ x : Ico K R, 0 < D x) ∧
                              (∃ a : ℝ, 0 < a ∧
                                Tendsto (fun x : Ico K R =>
                                  D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                                  (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
                              ∃ d dp : ℝ → ℝ,
                                (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
                                (∀ x : Ico K R,
                                  HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) ∧
                                  HasDerivWithinAt dp (V₀ x * D x) (Ico K R) (x : ℝ)) ∧
                                let ell : ℝ → ℝ := fun η => d η * ∫ s in K..η, (d s ^ 2)⁻¹
                                let ellp : ℝ → ℝ := fun η =>
                                  dp η * (∫ s in K..η, (d s ^ 2)⁻¹) + (d η)⁻¹
                                ell K = 0 ∧ ellp K = 1 ∧
                                (∀ x : Ico K R,
                                  HasDerivWithinAt ell (ellp x) (Ico K R) (x : ℝ) ∧
                                  HasDerivWithinAt ellp (V₀ x * ell x) (Ico K R) (x : ℝ)) ∧
                                (∀ x : Ico K R, ell x * dp x - ellp x * d x = -1) ∧
                                ∀ T : ℝ, ∀ hKT : K < T, T ≤ Λ →
                                  ∃ S Shat M : C(Icc K T, ℝ) →ₗ[ℝ] IntervalC1.Jet K T,
                                    let G : Icc K T → Icc K T → ℝ := fun x s =>
                                      if (x : ℝ) ≤ s then -ell x * d s else -d x * ell s
                                    let ha : -1 < K := by linarith only [hK₀, hK]
                                    let X := IntervalGaussian.jetNorm (b := T) ha c
                                    let Y := IntervalGaussian.sourceNorm (b := T) ha c
                                    (∀ x s : Icc K T,
                                      |G x s| ≤ Cbasic / (1 + min (x : ℝ) (s : ℝ)) *
                                        Real.exp (-2 * c * |(x : ℝ) ^ 2 - (s : ℝ) ^ 2|)) ∧
                                    (∀ x s : Icc K T, (x : ℝ) ≤ s →
                                      |-ellp x * d s| / (1 + (x : ℝ)) ≤
                                        Cbasic / (1 + min (x : ℝ) (s : ℝ)) *
                                          Real.exp (-2 * c * |(x : ℝ) ^ 2 - (s : ℝ) ^ 2|)) ∧
                                    (∀ x s : Icc K T, (s : ℝ) ≤ x →
                                      |-dp x * ell s| / (1 + (x : ℝ)) ≤
                                        Cbasic / (1 + min (x : ℝ) (s : ℝ)) *
                                          Real.exp (-2 * c * |(x : ℝ) ^ 2 - (s : ℝ) ^ 2|)) ∧
                                    (∀ s : Icc K T,
                                      -dp s * ell s - (-ellp s * d s) = 1) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      (∀ x : Icc K T, IntervalC1.value (S F) x =
                                        ∫ s in K..T,
                                          (if (x : ℝ) ≤ s then -ell x * d s else -d x * ell s) *
                                            IccExtend hKT.le F s) ∧
                                      (∃ g : ℝ → ℝ,
                                        (∀ x : Icc K T, g x = IntervalC1.velocity (S F) x) ∧
                                        (∀ x : Icc K T, HasDerivWithinAt g
                                          (V₀ x * IntervalC1.value (S F) x + F x)
                                          (Icc K T) (x : ℝ))) ∧
                                      IntervalC1.value (S F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧
                                      (IntervalC1.value (S F) ⟨T, hKT.le, le_rfl⟩ * dp T -
                                        IntervalC1.velocity (S F) ⟨T, hKT.le, le_rfl⟩ * d T = 0) ∧
                                      (∀ z : IntervalC1.Jet K T,
                                        (∃ g : ℝ → ℝ,
                                          (∀ x : Icc K T, g x = IntervalC1.velocity z x) ∧
                                          (∀ x : Icc K T, HasDerivWithinAt g
                                            (V₀ x * IntervalC1.value z x + F x)
                                            (Icc K T) (x : ℝ))) →
                                        IntervalC1.value z ⟨K, le_rfl, hKT.le⟩ = 0 →
                                        (IntervalC1.value z ⟨T, hKT.le, le_rfl⟩ * dp T -
                                          IntervalC1.velocity z ⟨T, hKT.le, le_rfl⟩ * d T = 0) →
                                        z = S F)) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      (∀ x : Icc K T, IntervalC1.value (M F) x =
                                        ∫ s in (x : ℝ)..T,
                                          ((s - x) - (s - x) ^ 2 / (2 * (R - x))) *
                                            IccExtend hKT.le F s) ∧
                                      (∃ g : ℝ → ℝ,
                                        (∀ x : Icc K T, g x = IntervalC1.velocity (M F) x) ∧
                                        (∀ x : Icc K T, HasDerivWithinAt g
                                          (IntervalC1.velocity (M F) x / (R - x) +
                                            IntervalC1.value (M F) x / (R - x) ^ 2 + F x)
                                          (Icc K T) (x : ℝ))) ∧
                                      IntervalC1.value (M F) ⟨T, hKT.le, le_rfl⟩ = 0 ∧
                                      IntervalC1.velocity (M F) ⟨T, hKT.le, le_rfl⟩ = 0 ∧
                                      (∀ z : IntervalC1.Jet K T,
                                        (∃ g : ℝ → ℝ,
                                          (∀ x : Icc K T, g x = IntervalC1.velocity z x) ∧
                                          (∀ x : Icc K T, HasDerivWithinAt g
                                            (IntervalC1.velocity z x / (R - x) +
                                              IntervalC1.value z x / (R - x) ^ 2 + F x)
                                            (Icc K T) (x : ℝ))) →
                                        IntervalC1.value z ⟨T, hKT.le, le_rfl⟩ = 0 →
                                        IntervalC1.velocity z ⟨T, hKT.le, le_rfl⟩ = 0 →
                                        z = M F)) ∧
                                    (∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
                                      (∀ x : Icc K T, Fhalf x = (R - x) ^ (1 / 2 : ℝ) * F x) ∧
                                      (∀ x : Icc K T, IntervalC1.value (Shat F) x =
                                        (R - x) ^ (-1 / 2 : ℝ) * IntervalC1.value (S Fhalf) x)) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      X p₀ (S F) ≤ Cbasic / K * Y p₀ F ∧
                                      X p₀ (M F) ≤ Cbasic / K * Y p₀ F) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      X pStar (Shat F - B T hKT F) ≤ Ccmp / R * Y p₀ F ∧
                                      X pStar (M F - Mlim T hKT F) ≤ Ccmp / R * Y p₀ F) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      X p₀ (S F) + X p₀ (Shat F) + X p₀ (B T hKT F) ≤
                                        Csame₀ / K * Y p₀ F ∧
                                      X p₀ (M F) + X p₀ (Mlim T hKT F) ≤
                                        Csame₀ / K * Y p₀ F) ∧
                                    (∀ F : C(Icc K T, ℝ),
                                      X pStar (S F) + X pStar (Shat F) + X pStar (B T hKT F) ≤
                                        CsameStar / K * Y pStar F ∧
                                      X pStar (M F) + X pStar (Mlim T hKT F) ≤
                                        CsameStar / K * Y pStar F) :=
by
  intro J hJ hJo p₀ hp₀
  obtain ⟨c, hc, l, hl, B, hB, A, hA, Q, hQ, hcβ, Kbase, hKbase,
    Clog₀, hClog₀, hinputs⟩ := ActualScalarComparisonInputs.exists_comparison_inputs J hJ hJo
  let K₀ := max Kbase (Real.sqrt ((p₀+2)/(c/2)))
  have hK₀ : 1 ≤ K₀ := (by norm_num : (1 : ℝ) ≤ 4).trans (hKbase.trans (le_max_left _ _))
  let D0 := 1/(2*c)
  let D1 := B/(2*c)+1
  let H := 4*D0*(D0+D1)/c
  let Cker := D0+B/(2*c)+D1
  let L := 8*Cker/c
  let Jker := 1/(4*c)+B/(4*c)+(B/(4*c)+1)
  let Lm := 8/c^2+2/c
  let Cm := 32/c^3+16/c^2
  have hD0 : 0 < D0 := by dsimp only [D0]; positivity
  have hD1 : 0 < D1 := by dsimp only [D1]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hCker : 0 < Cker := by dsimp only [Cker]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hJker : 0 < Jker := by dsimp only [Jker]; positivity
  have hLm : 0 < Lm := by dsimp only [Lm]; positivity
  have hCm : 0 < Cm := by dsimp only [Cm]; positivity
  let Cbasic := Cker+L+Lm
  let Csame := 2*L+32*Jker/c+2*Lm
  have hCbasic : 0 < Cbasic := by dsimp only [Cbasic]; positivity
  have hCsame : 0 < Csame := by dsimp only [Csame]; positivity
  have hClogpos : 0 < Clog₀ := (by positivity : 0 < 1+1/l).trans_le hClog₀
  refine ⟨c, hc, hcβ, K₀, hK₀, Clog₀, hClogpos, p₀+2, le_rfl,
    Cbasic, Csame, Csame, hCbasic, hCsame, hCsame, ?_⟩
  intro K hK Clog hClog
  have hK1 : 1 ≤ K := hK₀.trans hK
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hcutHalf : p₀+2 ≤ (c/2)*K^2 := (show (p₀+2) ≤ K^2*(c/2) from
    (div_le_iff₀ (div_pos hc (by norm_num))).mp
      (Real.sqrt_le_iff.mp ((le_max_right _ _).trans hK)).2).trans_eq (mul_comm _ _)
  have hcut : p₀+2 ≤ c*K^2 := hcutHalf.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hc] : c/2 ≤ c) (sq_nonneg K))
  let Cscmp := 1+(8*(Jker/c+2*Jker)/(c*K)+(L/K)*A*(L/K+H*Q)+H*Q)
  have hCscmp : 0 < Cscmp := by dsimp only [Cscmp]; positivity
  let Ccmp := Cscmp+Cm
  have hCcmp : 0 < Ccmp := add_pos hCscmp hCm
  obtain ⟨N, hN, hfamily⟩ := hinputs Clog hClog K ((le_max_left _ _).trans hK)
  refine ⟨Ccmp, hCcmp, N, hN, ?_⟩
  intro β hβ
  obtain ⟨dm, dmp, _hdmc, _hdmpc, hdmK, hdmlim, hmodel, hmratio, hradial⟩ := hfamily β hβ
  have hmodels := fun (T : ℝ) (hKT : K < T) =>
    WeberHalfLineScalarInverse.exists_inverse_of_decaying_model β.property.1 hKT dm dmp
      (fun x hx => ⟨(hmodel x hx).2.1, (hmodel x hx).2.2.1⟩)
      (fun x hx => (hmodel x hx).1) hdmlim
  choose Bmodel hBvalues hBcharacterization using hmodels
  let Mlim : ∀ T : ℝ, K < T → C(Icc K T, ℝ) →ₗ[ℝ] Jet K T :=
    fun _T hKT => ContinuousIntervalMagneticLimit.linearMap hKT
  refine ⟨Bmodel, Mlim, hBcharacterization,
    fun _T hKT F x => ContinuousIntervalMagneticLimit.value_linearMap hKT F x,
    fun _T hKT F x => ContinuousIntervalMagneticLimit.value_eq_halfline hKT F x, ?_⟩
  intro n hn U hU hmin R Λ V₀
  obtain ⟨hR2, hKL, hwindow, hKR, D, E, d, dp, hDK, hvalues, hjets, hFrob,
    hregular, hratio, _hnormalized, hcoefficient, hslope, _hsmallnum, hsmall⟩ :=
      hradial n hn U hU hmin
  have hpositive : ∀ x : Ico K R, 0 < D x := fun x =>
    (hvalues x).1 ▸ (hregular x).1
  have hfirst : ∀ x : Ico K R, HasDerivWithinAt d (dp x) (Ico K R) (x : ℝ) :=
    fun x => (hjets x).1.congr_deriv (hvalues x).2.symm
  have hsecond : ∀ x : Ico K R, HasDerivWithinAt dp (V₀ x*d x) (Ico K R) (x : ℝ) :=
    fun x => (hjets x).2.congr_deriv (congrArg (fun v => V₀ x*v) (hvalues x).1.symm)
  have hdK : d K = 1 := (hvalues ⟨K, le_rfl, hKR⟩).1.trans hDK
  refine ⟨hKL, by linarith only [hwindow, hR2], hKR, D, E, hDK, hpositive, hFrob,
    d, dp, hvalues, fun x => ⟨hfirst x, (hjets x).2⟩, ?_⟩
  refine ⟨companion_left d K,
    by simpa only [companionJet, hdK, inv_one] using companionJet_left d dp K,
    fun x => companion_jets_on_Ico
      (fun y hy => hfirst ⟨y, hy⟩) (fun y hy => hsecond ⟨y, hy⟩)
      (fun y hy => (hregular ⟨y, hy⟩).1.ne') x.property,
    fun x => companion_wronskian d dp K (hregular x).1.ne', ?_⟩
  intro T hKT hTL
  have hTR : T < R := by linarith only [hKT, hK1, hTL, hwindow]
  have hhalf : 2*T ≤ R := by linarith only [hKT, hK1, hTL, hwindow]
  have hsub : Icc K T ⊆ Ico K R := fun _ hx => ⟨hx.1, hx.2.trans_lt hTR⟩
  have hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x :=
    fun x hx => (hfirst ⟨x, hsub hx⟩).mono hsub
  have hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V₀ x*d x) (Icc K T) x :=
    fun x hx => (hsecond ⟨x, hsub hx⟩).mono hsub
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
  have hratio4 : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s/d x ≤ Real.exp (-(4*c)*(s^2-x^2)) :=
    fun x hx s hs hxs => hratio ⟨x, hsub hx⟩ ⟨s, hsub hs⟩ hxs
  have hjet : ∀ x ∈ Icc K T, |dp x| ≤ B*(1+x)*d x :=
    fun x hx => (hregular ⟨x, hsub hx⟩).2.2 (by linarith only [hx.2, hhalf])
  obtain ⟨Shat, hShat, hsame, hcomparison⟩ :=
    ScalarMixedComparison.exists_comparison hKT hK1 hhalf
      ((by norm_num : (1 : ℝ) ≤ 2).trans hR2.le) hc hB.le hA.le hQ.le hp₀ hcut
      hd hdp hpos hratio4 hjet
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
  let M := ContinuousIntervalGaugeResponse.linearMap hKT hTR
  have ha : -1 < K := by linarith only [hK1]
  have hRpos : 0 < R := by linarith only [hR2]
  have hcutHalf0 : p₀ ≤ (c/2)*K^2 := by linarith only [hcutHalf]
  have hcut0 : p₀ ≤ c*K^2 := by linarith only [hcut]
  have hratio2 : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s/d x ≤ 1*Real.exp (-(2*c)*(s^2-x^2)) := by
    intro x hx s hs hxs
    simpa only [one_mul] using (hratio4 x hx s hs hxs).trans
      (ScalarMixedGaussianWeightedBound.exp_rate_mono
        (by linarith only [hc] : 2*c ≤ 4*c) (by linarith only [hK1, hx.1]) hxs)
  have henv := ScalarMixedKernelGaussianEstimate.gaussian_envelopes
    hK1 hc zero_le_one hB.le (fun x hx => (hd x hx).continuousWithinAt) hpos hratio2 hjet
  simp only [one_pow, mul_one] at henv
  obtain ⟨_hCker0, hv, hleft, hright, _hjetkernel, hjump⟩ := henv
  have hkernelUpgrade (x s : Icc K T) :
      Cker/(1+min (x : ℝ) (s : ℝ))*Real.exp (-(2*c)*|(x : ℝ)^2-(s : ℝ)^2|) ≤
      Cbasic/(1+min (x : ℝ) (s : ℝ))*Real.exp (-2*c*|(x : ℝ)^2-(s : ℝ)^2|) := by
    rw [neg_mul (2 : ℝ) c]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (by dsimp only [Cbasic]; linarith only [hL, hLm] : Cker ≤ Cbasic)
        (by linarith only [hK1, le_min x.property.1 s.property.1])) (Real.exp_nonneg _)
  have hbasicS (F : C(Icc K T, ℝ)) :
      IntervalGaussian.jetNorm ha c p₀ (S F) ≤
        Cbasic/K*IntervalGaussian.sourceNorm ha c p₀ F :=
    (ScalarMixedGaussianWeightedBound.of_literal_formula_strong_ratio
      hKT hK1 hc hB.le hp₀ hcut0 hd hdp hpos hratio4 hjet S hSvalues F).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (by dsimp only [Cbasic]; linarith only [hCker, hLm] : L ≤ Cbasic) hKpos.le)
        (IntervalGaussian.sourceNorm_nonneg ha c p₀ F))
  have hbasicM (F : C(Icc K T, ℝ)) :
      IntervalGaussian.jetNorm ha c p₀ (M F) ≤
        Cbasic/K*IntervalGaussian.sourceNorm ha c p₀ F :=
    (MagneticWeighted.gauge_jetNorm_le hKT hTR hK1 hc hcutHalf0 F).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (by dsimp only [Cbasic]; linarith only [hCker, hL] : Lm ≤ Cbasic) hKpos.le)
        (IntervalGaussian.sourceNorm_nonneg ha c p₀ F))
  have hcmpS (F : C(Icc K T, ℝ)) :
      IntervalGaussian.jetNorm ha c (p₀+2) (Shat F-Bmodel T hKT F) ≤
        Ccmp/R*IntervalGaussian.sourceNorm ha c p₀ F :=
    (hcomparison F).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (by dsimp only [Ccmp]; linarith only [hCm] : Cscmp ≤ Ccmp) hRpos.le)
      (IntervalGaussian.sourceNorm_nonneg ha c p₀ F))
  have hcmpM (F : C(Icc K T, ℝ)) :
      IntervalGaussian.jetNorm ha c (p₀+2) (M F-Mlim T hKT F) ≤
        Ccmp/R*IntervalGaussian.sourceNorm ha c p₀ F :=
    (IntervalGaussian.jetNorm_mono_exponent ha (zero_le_one.trans hK1) c
      (by linarith : p₀ ≤ p₀+2) (M F-Mlim T hKT F)).trans
      ((MagneticWeighted.gauge_sub_limit_jetNorm_le hKT hTR hK1 hc hcutHalf0
        hRpos (by linarith only [hhalf]) F).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (by dsimp only [Ccmp]; linarith only [hCscmp] : Cm ≤ Ccmp) hRpos.le)
          (IntervalGaussian.sourceNorm_nonneg ha c p₀ F)))
  have hsameJoint (p : ℝ) (hp : 0 ≤ p) (hpcut : p ≤ (c/2)*K^2)
      (F : C(Icc K T, ℝ)) :
      (IntervalGaussian.jetNorm ha c p (S F)+IntervalGaussian.jetNorm ha c p (Shat F)+
        IntervalGaussian.jetNorm ha c p (Bmodel T hKT F) ≤
          Csame/K*IntervalGaussian.sourceNorm ha c p F) ∧
      (IntervalGaussian.jetNorm ha c p (M F)+IntervalGaussian.jetNorm ha c p (Mlim T hKT F) ≤
          Csame/K*IntervalGaussian.sourceNorm ha c p F) := by
    have hcutp : p ≤ c*K^2 := hpcut.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hc] : c/2 ≤ c) (sq_nonneg K))
    have hs := hsame p hp hcutp F
    have hm := add_le_add (MagneticWeighted.gauge_jetNorm_le hKT hTR hK1 hc hpcut F)
      (MagneticWeighted.limit_jetNorm_le hKT hK1 hc hpcut F)
    have hn := IntervalGaussian.sourceNorm_nonneg ha c p F
    refine ⟨hs.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by dsimp only [Csame]; linarith only [hLm] : 2*L+32*Jker/c ≤ Csame) hKpos.le) hn), ?_⟩
    calc
      _ ≤ Lm/K*IntervalGaussian.sourceNorm ha c p F+
          Lm/K*IntervalGaussian.sourceNorm ha c p F := hm
      _ = (2*Lm)/K*IntervalGaussian.sourceNorm ha c p F := by ring
      _ ≤ Csame/K*IntervalGaussian.sourceNorm ha c p F :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (by dsimp only [Csame]; exact le_add_of_nonneg_left (by positivity) : 2*Lm ≤ Csame) hKpos.le) hn
  refine ⟨S, Shat, M,
    fun x s => (hv x x.property s s.property).trans (hkernelUpgrade x s),
    fun x s hxs => (hleft x x.property s s.property hxs).trans (hkernelUpgrade x s),
    fun x s hsx => (hright x x.property s s.property hsx).trans (hkernelUpgrade x s),
    fun s => hjump s s.property, fun F => (hScharacterization F).2,
    ?_, hShat, fun F => ⟨hbasicS F, hbasicM F⟩, fun F => ⟨hcmpS F, hcmpM F⟩,
    hsameJoint p₀ hp₀ hcutHalf0, hsameJoint (p₀+2) (by linarith only [hp₀]) hcutHalf⟩
  intro F
  refine ⟨ContinuousIntervalGaugeResponse.value_linearMap hKT hTR F,
    ⟨IccExtend hKT.le (velocity (M F)),
      fun x => IccExtend_of_mem hKT.le (velocity (M F)) x.property,
      ContinuousIntervalGaugeResponse.hasDerivWithinAt_velocity hKT hTR F⟩,
    ContinuousIntervalGaugeResponse.value_terminal hKT hTR F,
    ContinuousIntervalGaugeResponse.velocity_terminal hKT hTR F,
    ContinuousIntervalGaugeResponse.eq_linearMap_of_within_second hKT hTR F⟩

end GiantVortex.Internal
end
