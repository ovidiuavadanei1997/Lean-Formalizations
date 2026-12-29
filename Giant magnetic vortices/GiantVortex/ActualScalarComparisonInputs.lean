module

public import GiantVortex.ActualScalarGaussianBoundsRegular
public import GiantVortex.ActualScalarGaussianBoundsWeber
public import GiantVortex.ScalarMixedGaussianWeightedBound
public import GiantVortex.RegularOriginFiniteScalarInverse
public import GiantVortex.ActualScalarComparisonInputsGeometry
public import GiantVortex.ActualScalarComparisonInputsRiccati
public import GiantVortex.ActualScalarComparisonInputsEndpoint
public import GiantVortex.EmptyCoreCoefficientCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual coefficient and logarithmic-slope inputs with source-compatible uniform quantifiers. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ActualScalarComparisonInputs
open ActualScalarGaussianBounds RadialFrobenius ScalarReductionOfOrder

/-- Common regular and Weber frames, with the Weber model chosen before radial data. -/
theorem exists_comparison_inputs (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) :
    ∃ c : ℝ, 0 < c ∧ ∃ l : ℝ, 0 < l ∧ ∃ B : ℝ, 0 < B ∧
      ∃ A : ℝ, 0 < A ∧ ∃ Q : ℝ, 0 < Q ∧
      (∀ β ∈ J, c < Real.sqrt (β : ℝ) / 2) ∧
      ∃ K₀ : ℝ, 4 ≤ K₀ ∧ ∃ Clog₀ : ℝ, 1 + 1 / l ≤ Clog₀ ∧
      ∀ Clog : ℝ, Clog₀ ≤ Clog → ∀ K : ℝ, K₀ ≤ K →
      ∃ N : ℕ, ∃ hN : 2 ≤ N, ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
      ∃ dm dmp : ℝ → ℝ, Continuous dm ∧ Continuous dmp ∧ dm K = 1 ∧
        Tendsto dm atTop (𝓝 0) ∧
        (∀ x ∈ Ici K, 0 < dm x ∧ HasDerivAt dm (dmp x) x ∧
          HasDerivAt dmp (((β : ℝ) * x ^ 2 - β) * dm x) x ∧
          l * (1 + x) ≤ -dmp x / dm x ∧ |dmp x| ≤ B * (1 + x) * dm x) ∧
        (∀ x ∈ Ici K, ∀ s ∈ Ici x,
          dm s / dm x ≤ Real.exp (-(4 * c) * (s ^ 2 - x ^ 2))) ∧
        ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ),
        ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let Λ := Clog * Real.sqrt (Real.log R)
        let V₀ : ℝ → ℝ := fun x =>
          ((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - (β : ℝ) - 1 / (4 * (R - x) ^ 2)
        2 < R ∧ K < Λ ∧ 2 * Λ < R / 2 ∧
        ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ), ∃ d dp : ℝ → ℝ,
          D ⟨K, le_rfl, hKR⟩ = 1 ∧
          (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
          (∀ x : Ico K R, HasDerivWithinAt d (E x) (Ico K R) (x : ℝ) ∧
            HasDerivWithinAt dp (V₀ x * D x) (Ico K R) (x : ℝ)) ∧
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
          (∀ x ∈ Icc K (2 * Λ), |V₀ x - ((β : ℝ) * x ^ 2 - β)| ≤ A / R * (1 + x) ^ 3) ∧
          (∀ x ∈ Icc K Λ, |-dp x / d x - -dmp x / dm x| ≤ Q / R * (1 + x) ^ 2) ∧
          Q / (4 * c) * (1 + Λ) / R ≤ 1 / 2 ∧
          (∀ T ∈ Icc K Λ, |(-dp T / d T - -dmp T / dm T) * dm T * companion dm K T| ≤ 1 / 2) := by
  obtain ⟨ar, har, lr, hlr, Br, hBr, Kr, hKr, hr⟩ := exists_regular_estimates J hJ
  obtain ⟨m, hm, hmβ, Bm, hBm, Km, _hKm, hmodel⟩ := exists_weber_estimates J hJ
  obtain ⟨Kf, _hKf, hframe⟩ := RegularOriginFiniteScalarInverse.exists_positive_regular_frame J hJ hJo
  obtain ⟨A, hA, hgeom⟩ := exists_coefficient_windows J hJ hJo
  let c := min (ar / 4) (m / 64)
  let l := min lr (m / 4)
  let B := max Br Bm
  have hc : 0 < c := lt_min (div_pos har (by norm_num)) (div_pos hm (by norm_num))
  have hl : 0 < l := lt_min hlr (div_pos hm (by norm_num))
  have hB : 0 < B := hBr.trans_le (le_max_left _ _)
  let Q := A * (4 / l + 4 / l ^ 2) + 3 * (B + B)
  have hQ : 0 < Q := by positivity
  have hca : 4 * c ≤ ar := by linarith only [min_le_left (ar / 4) (m / 64)]
  have hcm : 4 * c ≤ m / 8 := by linarith only [hm, min_le_right (ar / 4) (m / 64)]
  refine ⟨c, hc, l, hl, B, hB, A, hA, Q, hQ,
    fun β hβ => by linarith only [hmβ β hβ, hm, min_le_right (ar / 4) (m / 64)],
    max Kr (max Km Kf), hKr.trans (le_max_left _ _), 1 + 1 / l, le_rfl,
    fun Clog hClog K hK => ?_⟩
  have hK1 : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 4).trans
    (hKr.trans ((le_max_left _ _).trans hK))
  obtain ⟨Nr, _hNr, hrK⟩ := hr K ((le_max_left _ _).trans hK)
  obtain ⟨Nf, _hNf, hfK⟩ := hframe K (((le_max_right _ _).trans (le_max_right _ _)).trans hK)
  have hClog0 : 0 < Clog := (by positivity : 0 < 1 + 1 / l).trans_le hClog
  obtain ⟨Ng, hNg, hgK⟩ := hgeom K hK1 Clog hClog0 (Q / (4 * c))
  refine ⟨max Ng (max Nr Nf), hNg.trans (le_max_left _ _), fun β hβ => ?_⟩
  obtain ⟨dm, dmp, hdmc, hdmpc, hdmK, hdmlim, hmstate, hmratio⟩ :=
    hmodel K (((le_max_left _ _).trans (le_max_right _ _)).trans hK) β hβ
  have hmod : ∀ x ∈ Ici K, 0 < dm x ∧ HasDerivAt dm (dmp x) x ∧
      HasDerivAt dmp (((β : ℝ) * x ^ 2 - β) * dm x) x ∧
      l * (1 + x) ≤ -dmp x / dm x ∧ |dmp x| ≤ B * (1 + x) * dm x :=
    fun x hx => ⟨(hmstate x hx).1, (hmstate x hx).2.1, (hmstate x hx).2.2.1,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith only [hK1, show K ≤ x from hx])).trans
        (hmstate x hx).2.2.2.1,
      ((hmstate x hx).2.2.2.2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hK1, show K ≤ x from hx]))
        (hmstate x hx).1.le)⟩
  have hm4 : ∀ x ∈ Ici K, ∀ s ∈ Ici x,
      dm s / dm x ≤ Real.exp (-(4 * c) * (s ^ 2 - x ^ 2)) :=
    fun x hx s hs => (hmratio x hx s hs).trans (ScalarMixedGaussianWeightedBound.exp_rate_mono hcm
      ((zero_le_one.trans hK1).trans hx) hs)
  refine ⟨dm, dmp, hdmc, hdmpc, hdmK, hdmlim, hmod, hm4, ?_⟩
  intro n hn U hU hmin R Λ V₀
  obtain ⟨hR2, hKL, hhalf, hsmall, hcoeff⟩ := hgK β hβ n ((le_max_left _ _).trans hn) U hU hmin
  obtain ⟨hKR, D, E, d, dp, hDK, hvalues, hjets, hlim, _hpositive⟩ :=
    hfK β hβ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) U hU hmin
  obtain ⟨hbounds, hratio, hnormalized⟩ := hrK β hβ n
    (((le_max_left _ _).trans (le_max_right _ _)).trans hn) U hU hmin hKR D E d dp hDK hvalues hjets hlim
  have hreg : ∀ x : Ico K R, 0 < d x ∧ l * (1 + (x : ℝ)) ≤ -dp x / d x ∧
      ((x : ℝ) ≤ R / 2 → |dp x| ≤ B * (1 + (x : ℝ)) * d x) := fun x =>
    ⟨(hbounds x).1,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith only [hK1, x.property.1])).trans
        (hbounds x).2.1,
      fun hx => ((hbounds x).2.2 hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hK1, x.property.1]))
        (hbounds x).1.le)⟩
  have hr4 : ∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
      d y / d x ≤ Real.exp (-(4 * c) * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2)) :=
    fun x y hxy => (hratio x y hxy).trans (ScalarMixedGaussianWeightedBound.exp_rate_mono hca
      ((zero_le_one.trans hK1).trans x.property.1) hxy)
  have hR1 : 1 ≤ R := by linarith only [hR2]
  have hΛ : 0 < Λ := (zero_lt_one.trans_le hK1).trans hKL
  have hdom : Icc K (2 * Λ) ⊆ Ico K R := fun x hx =>
    ⟨hx.1, by linarith only [hx.2, hhalf, hR1]⟩
  have hd : ∀ x ∈ Icc K (2 * Λ), HasDerivWithinAt d (dp x) (Icc K (2 * Λ)) x := fun x hx =>
    (((hjets ⟨x, hdom hx⟩).1).mono hdom).congr_deriv ((hvalues ⟨x, hdom hx⟩).2).symm
  have hdp : ∀ x ∈ Icc K (2 * Λ), HasDerivWithinAt dp (V₀ x * d x) (Icc K (2 * Λ)) x :=
    fun x hx => (((hjets ⟨x, hdom hx⟩).2).mono hdom).congr_deriv
      (congrArg (fun a => V₀ x * a) ((hvalues ⟨x, hdom hx⟩).1).symm)
  have hVC : ContinuousOn V₀ (Icc K (2 * Λ)) := fun x hx =>
    (EmptyCore.potential_hasDerivAt (n : ℝ) R (β : ℝ) x
      (sub_pos.mpr (hdom hx).2).ne').continuousAt.continuousWithinAt
  have hVW : ContinuousOn (fun x => V₀ x - ((β : ℝ) * x ^ 2 - β)) (Icc K (2 * Λ)) :=
    hVC.sub (((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).continuousOn)
  have hinner : ∀ x ∈ Icc K Λ, |-dp x / d x - -dmp x / dm x| ≤ Q / R * (1 + x) ^ 2 :=
    inner_slope_bound hK1 hR1 hKL (by linarith only [hhalf, hΛ, hR1]) hl hA.le hB.le
      (logarithmic_window_exponent_lower hl hClog hR1) hd hdp
      (fun x hx => (hmod x hx.1).2.1.hasDerivWithinAt)
      (fun x hx => (hmod x hx.1).2.2.1.hasDerivWithinAt)
      (fun x hx => ⟨(hreg ⟨x, hdom hx⟩).1, (hreg ⟨x, hdom hx⟩).2.1,
        (hreg ⟨x, hdom hx⟩).2.2 (hx.2.trans hhalf.le)⟩)
      (fun x hx => ⟨(hmod x hx.1).1, (hmod x hx.1).2.2.2⟩) hVW hcoeff
  refine ⟨hR2, hKL, hhalf, hKR, D, E, d, dp, hDK, hvalues, hjets, hlim, hreg, hr4,
    hnormalized, hcoeff, hinner, hsmall, ?_⟩
  intro T hT
  have hend := endpoint_product_bound hK1 hc hQ.le (zero_lt_one.trans_le hR1)
    hdmc.continuousOn (fun x hx => (hmod x hx.1).1)
    (fun x hx s _hs hxs => hm4 x hx.1 s hxs) hT (hinner T hT)
  exact hend.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (1 : ℝ)) hT.2) (by positivity : 0 ≤ Q / (4 * c)))
    (zero_lt_one.trans_le hR1).le).trans hsmall)

end GiantVortex.ActualScalarComparisonInputs
end
