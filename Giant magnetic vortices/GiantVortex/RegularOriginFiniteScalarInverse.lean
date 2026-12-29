module

public import GiantVortex.Frozen.RegularOriginWellDefinedV1
public import GiantVortex.Frozen.RegularOriginRiccatiBoundsV1
public import GiantVortex.ContinuousIntervalMixedInverse

/-! Actual finite scalar inverses using the unique normalized regular-origin state. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex.RegularOriginFiniteScalarInverse
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

theorem exists_positive_regular_frame (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ), ∃ d dp : ℝ → ℝ,
          D ⟨K, le_rfl, hKR⟩ = 1 ∧
          (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
          (∀ x : Ico K R,
            HasDerivWithinAt d (E x) (Ico K R) (x : ℝ) ∧
            HasDerivWithinAt dp
              ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 -
                (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x) (Ico K R) (x : ℝ)) ∧
          (∃ a : ℝ, 0 < a ∧
            Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
              (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
          (∀ x : Ico K R, 0 < D x) := by
  obtain ⟨K₁, hK₁, hfirst⟩ := regular_origin_well_defined J hJ hJo
  obtain ⟨K₂, _hK₂, hsecond⟩ := regular_origin_riccati_bounds J hJ hJo
  refine ⟨max K₁ K₂, hK₁.trans_le (le_max_left _ _), ?_⟩
  intro K hK
  obtain ⟨N₁, hN₁, hfirstK⟩ := hfirst K ((le_max_left _ _).trans hK)
  obtain ⟨c, _hc, C, _hC, N₂, _hN₂, hsecondK⟩ := hsecond K ((le_max_right _ _).trans hK)
  refine ⟨max N₁ N₂, hN₁.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R
  obtain ⟨hKR₀, D₀, hD₀, hunique⟩ := hfirstK β hβ n ((le_max_left _ _).trans hn) U hU hmin
  obtain ⟨_hKR, D, E, hDK, hrep, hlim, hbounds, _hratio⟩ :=
    hsecondK β hβ n ((le_max_right _ _).trans hn) U hU hmin
  have hDD₀ : D = D₀ := hunique D ⟨hDK, ⟨E, hrep⟩, hlim⟩
  subst D
  obtain ⟨d, dp, hvalues, hjets⟩ := hrep
  exact ⟨hKR₀, D₀, E, d, dp, hD₀.1, hvalues, hjets, hD₀.2.2, fun x => (hbounds x).1⟩

/-- Source-only actual finite inverses, on every finite interval below the same magnetic radius. -/
theorem exists_finite_scalar_inverse (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        ∃ hKR : K < R, ∃ D E : C(Ico K R, ℝ), ∃ d dp : ℝ → ℝ,
          D ⟨K, le_rfl, hKR⟩ = 1 ∧
          (∀ x : Ico K R, d x = D x ∧ dp x = E x) ∧
          (∀ x : Ico K R,
            HasDerivWithinAt d (E x) (Ico K R) (x : ℝ) ∧
            HasDerivWithinAt dp
              ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 -
                (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x) (Ico K R) (x : ℝ)) ∧
          (∃ a : ℝ, 0 < a ∧
            Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
              (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) ∧
          (∀ x : Ico K R, 0 < D x) ∧
          let V₀ : ℝ → ℝ := fun x =>
            ((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - (β : ℝ) - 1 / (4 * (R - x) ^ 2)
          ∀ (T : ℝ) (hKT : K < T), T < R →
            ∃ hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x,
            ∃ hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V₀ x * d x) (Icc K T) x,
            ∃ hne : ∀ x ∈ Icc K T, d x ≠ 0,
            let ell := companion d K
            let ellp := companionJet d dp K
            let dJ := ofFunctions d dp (fun x hx => (hd x hx).continuousWithinAt)
              (fun x hx => (hdp x hx).continuousWithinAt) hd
            let ellJ := ofFunctions ell ellp (continuousOn_companion hd hne)
              (continuousOn_companionJet hd hdp hne) (fun _x hx => hasDerivWithinAt_companion hd hne hx)
            ∃ S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
              S = mixedIntegralOperator hKT dJ ellJ ∧
              ∀ F : C(Icc K T, ℝ),
                (∀ x : Icc K T, value (S F) x = response d ell (IccExtend hKT.le F) K T x) ∧
                (∀ x : Icc K T, velocity (S F) x = responseJet d dp ell ellp (IccExtend hKT.le F) K T x) ∧
                (∀ x : Icc K T, value (S F) x = ∫ s in K..T,
                  (if (x : ℝ) ≤ s then -ell x * d s else -d x * ell s) * IccExtend hKT.le F s) ∧
                (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity (S F) x) ∧
                  ∀ x : Icc K T, HasDerivWithinAt g (V₀ x * value (S F) x + F x) (Icc K T) (x : ℝ)) ∧
                value (S F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧
                (value (S F) ⟨T, hKT.le, le_rfl⟩ * dp T - velocity (S F) ⟨T, hKT.le, le_rfl⟩ * d T = 0) ∧
                (∀ z : Jet K T,
                  (∀ y ∈ Ioo K T, HasDerivAt (IccExtend hKT.le (velocity z))
                    (V₀ y * IccExtend hKT.le (value z) y + IccExtend hKT.le F y) y) →
                  value z ⟨K, le_rfl, hKT.le⟩ = 0 →
                  (value z ⟨T, hKT.le, le_rfl⟩ * dp T - velocity z ⟨T, hKT.le, le_rfl⟩ * d T = 0) → z = S F) ∧
                (∀ z : Jet K T,
                  (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity z x) ∧
                    ∀ x : Icc K T, HasDerivWithinAt g (V₀ x * value z x + F x) (Icc K T) (x : ℝ)) →
                  value z ⟨K, le_rfl, hKT.le⟩ = 0 →
                  (value z ⟨T, hKT.le, le_rfl⟩ * dp T - velocity z ⟨T, hKT.le, le_rfl⟩ * d T = 0) → z = S F) := by
  obtain ⟨K₀, hK₀, hframe⟩ := exists_positive_regular_frame J hJ hJo
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  obtain ⟨N, hN, hdata⟩ := hframe K hK
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin R
  obtain ⟨hKR, D, E, d, dp, hDK, hvalues, hjets, hlim, hpos⟩ := hdata β hβ n hn U hU hmin
  refine ⟨hKR, D, E, d, dp, hDK, hvalues, hjets, hlim, hpos, ?_⟩
  intro V₀ T hKT hTR
  have hsub : Icc K T ⊆ Ico K R := fun _ hx => ⟨hx.1, hx.2.trans_lt hTR⟩
  have hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x := fun x hx =>
    (((hjets ⟨x, hsub hx⟩).1).mono hsub).congr_deriv ((hvalues ⟨x, hsub hx⟩).2).symm
  have hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V₀ x * d x) (Icc K T) x := fun x hx =>
    (((hjets ⟨x, hsub hx⟩).2).mono hsub).congr_deriv
      (congrArg (fun a => V₀ x * a) ((hvalues ⟨x, hsub hx⟩).1).symm)
  have hne : ∀ x ∈ Icc K T, d x ≠ 0 := fun x hx =>
    ne_of_gt ((hpos ⟨x, hsub hx⟩).trans_eq ((hvalues ⟨x, hsub hx⟩).1).symm)
  exact ⟨hd, hdp, hne, ContinuousIntervalMixedInverse.exists_mixedInverse hKT
    (fun x hx => (hd x hx).continuousWithinAt) (fun x hx => (hdp x hx).continuousWithinAt)
    (continuousOn_companion hd hne) (continuousOn_companionJet hd hdp hne) hd hdp
    (fun _ hx => hasDerivWithinAt_companion hd hne hx)
    (fun _ hx => hasDerivWithinAt_companionJet hd hdp hne hx) hne (companion_left d K)
    (fun x hx => companion_wronskian d dp K (hne x hx))⟩

end GiantVortex.RegularOriginFiniteScalarInverse
end
