module

import GiantVortex.Internal.RegularOriginMixedGreenProviderV1
public import GiantVortex.GaussianIntervalWeight
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.Linarith

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex

/-- Lemma 10.5, with intrinsic interval jets and the literal weighted sum norms.
The limiting scalar response is characterized on the entire half-line after
zero extension, with its second derivative required on each side of T. -/
theorem regular_origin_mixed_green :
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
  exact GiantVortex.Internal.regular_origin_mixed_green_v1

end GiantVortex
end

