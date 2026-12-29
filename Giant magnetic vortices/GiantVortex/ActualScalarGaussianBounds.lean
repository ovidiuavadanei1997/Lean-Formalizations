module

public import GiantVortex.ActualScalarGaussianBoundsRegular
public import GiantVortex.ActualScalarGaussianBoundsWeber
public import GiantVortex.ScalarMixedGaussianWeightedBound
public import GiantVortex.RegularOriginFiniteScalarInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Common actual regular and Weber data with baseline Gaussian operator estimates. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex.ActualScalarGaussianBounds
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus RadialFrobenius

/-- Uniform constants precede K; every literal inverse on these same frames has the baseline bound. -/
theorem exists_common_bounds (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJo : OrdConnected J) :
    ∃ c : ℝ, 0 < c ∧ ∃ l : ℝ, 0 < l ∧ ∃ B : ℝ, 0 < B ∧
      (∀ β ∈ J, c < Real.sqrt (β : ℝ) / 2) ∧
      ∃ K₀ : ℝ, ∃ hK₀ : 4 ≤ K₀, ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ), ∃ d dp dm dmp : ℝ → ℝ,
          D ⟨K, le_rfl, hKR⟩ = 1 ∧
          (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
          (∀ x : Ico K R,
            HasDerivWithinAt d (E x) (Ico K R) (x : ℝ) ∧
            HasDerivWithinAt dp
              ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 -
                (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x) (Ico K R) (x : ℝ)) ∧
          (∃ z : ℝ, 0 < z ∧ Tendsto
            (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
            (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 z)) ∧
          (∀ x : Ico K R, 0 < d x ∧ l * (1 + (x : ℝ)) ≤ -dp x / d x ∧
            ((x : ℝ) ≤ R / 2 → |dp x| ≤ B * (1 + (x : ℝ)) * d x)) ∧
          (∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
            d y / d x ≤ Real.exp (-(4 * c) * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2))) ∧
          (let af := -((n : ℝ) ^ 2 / (2 * R ^ 2)) - (β : ℝ) / 4
           let bf := (n : ℝ) ^ 2 / (4 * R ^ 4)
           (∀ x : Ico K R, D x = normalizedValueMap n af bf K R x) ∧
             ∀ x : Ico K R, E x = normalizedJetMap n af bf K R x) ∧
          Continuous dm ∧ Continuous dmp ∧ dm K = 1 ∧ Tendsto dm atTop (𝓝 0) ∧
          (∀ x ∈ Ici K, 0 < dm x ∧ HasDerivAt dm (dmp x) x ∧
            HasDerivAt dmp (((β : ℝ) * x ^ 2 - β) * dm x) x ∧
            l * (1 + x) ≤ -dmp x / dm x ∧ |dmp x| ≤ B * (1 + x) * dm x) ∧
          (∀ x ∈ Ici K, ∀ s ∈ Ici x,
            dm s / dm x ≤ Real.exp (-(4 * c) * (s ^ 2 - x ^ 2))) ∧
          let C := 8 * (1 / (2 * c) + B / (2 * c) + (B / (2 * c) + 1)) / c
          (∀ (T : ℝ) (hKT : K < T), T < R → T ≤ R / 2 →
            ∀ S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
            (∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
              value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x) →
            ∀ p : ℝ, 0 ≤ p → p ≤ c * K ^ 2 → ∀ F : C(Icc K T, ℝ),
              IntervalGaussian.jetNorm (by linarith only [hK₀, hK]) c p (S F) ≤
                (C / K) * IntervalGaussian.sourceNorm (by linarith only [hK₀, hK]) c p F) ∧
          (∀ (T : ℝ) (hKT : K < T), ∀ S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
            (∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
              value (S F) x = response dm (companion dm K) (IccExtend hKT.le F) K T x) →
            ∀ p : ℝ, 0 ≤ p → p ≤ c * K ^ 2 → ∀ F : C(Icc K T, ℝ),
              IntervalGaussian.jetNorm (by linarith only [hK₀, hK]) c p (S F) ≤
                (C / K) * IntervalGaussian.sourceNorm (by linarith only [hK₀, hK]) c p F) := by
  obtain ⟨a, ha, lr, hlr, Br, hBr, Kr, hKr, hr⟩ := exists_regular_estimates J hJ
  obtain ⟨m, hm, hmβ, Bm, hBm, Km, _hKm, hmodel⟩ := exists_weber_estimates J hJ
  obtain ⟨Kf, _hKf, hframe⟩ := RegularOriginFiniteScalarInverse.exists_positive_regular_frame J hJ hJo
  let c := min (a / 4) (m / 64)
  have hc : 0 < c := lt_min (div_pos ha (by norm_num)) (div_pos hm (by norm_num))
  have hca : 4 * c ≤ a := by linarith only [min_le_left (a / 4) (m / 64)]
  have hcm : 4 * c ≤ m / 8 := by linarith only [hm, min_le_right (a / 4) (m / 64)]
  refine ⟨c, hc, min lr (m / 4), lt_min hlr (div_pos hm (by norm_num)),
    max Br Bm, hBr.trans_le (le_max_left _ _),
    fun β hβ => by linarith only [hmβ β hβ, hm, min_le_right (a / 4) (m / 64)],
    max Kr (max Km Kf), hKr.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨Nr, hNr, hrK⟩ := hr K ((le_max_left _ _).trans hK)
  obtain ⟨Nf, _hNf, hfK⟩ := hframe K (((le_max_right _ _).trans (le_max_right _ _)).trans hK)
  refine ⟨max Nr Nf, hNr.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R
  obtain ⟨hKR, D, E, d, dp, hDK, hvalues, hjets, hlim, _hpositive⟩ :=
    hfK β hβ n ((le_max_right _ _).trans hn) U hU hmin
  obtain ⟨hbounds, hratio, hnormalized⟩ := hrK β hβ n ((le_max_left _ _).trans hn)
    U hU hmin hKR D E d dp hDK hvalues hjets hlim
  obtain ⟨dm, dmp, hdmc, hdmpc, hdmK, hdmlim, hmstate, hmratio⟩ :=
    hmodel K (((le_max_left _ _).trans (le_max_right _ _)).trans hK) β hβ
  have hK1 : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 4).trans
    (hKr.trans ((le_max_left _ _).trans hK))
  have hr4 : ∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
      d y / d x ≤ Real.exp (-(4 * c) * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2)) :=
    fun x y hxy => (hratio x y hxy).trans (ScalarMixedGaussianWeightedBound.exp_rate_mono hca
      ((zero_le_one.trans hK1).trans x.property.1) hxy)
  have hm4 : ∀ x ∈ Ici K, ∀ s ∈ Ici x,
      dm s / dm x ≤ Real.exp (-(4 * c) * (s ^ 2 - x ^ 2)) :=
    fun x hx s hs => (hmratio x hx s hs).trans (ScalarMixedGaussianWeightedBound.exp_rate_mono hcm
      ((zero_le_one.trans hK1).trans hx) hs)
  have hreg : ∀ x : Ico K R, 0 < d x ∧ min lr (m / 4) * (1 + (x : ℝ)) ≤ -dp x / d x ∧
      ((x : ℝ) ≤ R / 2 → |dp x| ≤ max Br Bm * (1 + (x : ℝ)) * d x) := fun x =>
    ⟨(hbounds x).1,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith only [hK1, x.property.1])).trans
        (hbounds x).2.1,
      fun hx => ((hbounds x).2.2 hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hK1, x.property.1]))
        (hbounds x).1.le)⟩
  have hmod : ∀ x ∈ Ici K, 0 < dm x ∧ HasDerivAt dm (dmp x) x ∧
      HasDerivAt dmp (((β : ℝ) * x ^ 2 - β) * dm x) x ∧
      min lr (m / 4) * (1 + x) ≤ -dmp x / dm x ∧ |dmp x| ≤ max Br Bm * (1 + x) * dm x :=
    fun x hx => ⟨(hmstate x hx).1, (hmstate x hx).2.1, (hmstate x hx).2.2.1,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith only [hK1, show K ≤ x from hx])).trans
        (hmstate x hx).2.2.2.1,
      ((hmstate x hx).2.2.2.2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hK1, show K ≤ x from hx]))
        (hmstate x hx).1.le)⟩
  refine ⟨hKR, D, E, d, dp, dm, dmp, hDK, hvalues, hjets, hlim, hreg, hr4,
    hnormalized, hdmc, hdmpc, hdmK, hdmlim, hmod, hm4, ?_, ?_⟩
  · intro T hKT hTR hhalf S hS p hp hpcut F
    have hsub : Icc K T ⊆ Ico K R := fun _ hx => ⟨hx.1, hx.2.trans_lt hTR⟩
    have hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x := fun x hx =>
      (((hjets ⟨x, hsub hx⟩).1).mono hsub).congr_deriv ((hvalues ⟨x, hsub hx⟩).2).symm
    have hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp
        ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - (β : ℝ) -
          1 / (4 * (R - x) ^ 2)) * d x) (Icc K T) x := fun x hx =>
      (((hjets ⟨x, hsub hx⟩).2).mono hsub).congr_deriv
        (congrArg (fun a => (((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - (β : ℝ) -
          1 / (4 * (R - x) ^ 2)) * a) ((hvalues ⟨x, hsub hx⟩).1).symm)
    exact ScalarMixedGaussianWeightedBound.of_literal_formula_strong_ratio hKT hK1 hc
      (hBr.le.trans (le_max_left _ _)) hp hpcut hd hdp (fun x hx => (hreg ⟨x, hsub hx⟩).1)
      (fun x hx s hs hxs => hr4 ⟨x, hsub hx⟩ ⟨s, hsub hs⟩ hxs)
      (fun x hx => (hreg ⟨x, hsub hx⟩).2.2 (hx.2.trans hhalf)) S hS F
  · exact fun _T hKT S hS p hp hpcut F =>
      ScalarMixedGaussianWeightedBound.of_literal_formula_strong_ratio hKT hK1 hc
        (hBr.le.trans (le_max_left _ _)) hp hpcut
        (fun x hx => (hmod x hx.1).2.1.hasDerivWithinAt)
        (fun x hx => (hmod x hx.1).2.2.1.hasDerivWithinAt)
        (fun x hx => (hmod x hx.1).1) (fun x hx s _hs hxs => hm4 x hx.1 s hxs)
        (fun x hx => (hmod x hx.1).2.2.2.2) S hS F

end GiantVortex.ActualScalarGaussianBounds
end
