module

public import GiantVortex.PrivateNormalizedRayAlgebra

/-! Actual normalized uniqueness, full raw recessive classification and
unique amplitude/error for arbitrary continuous weighted-L1 perturbations. -/

public section
open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.WeberRawClassification

open WeberActualModelKernel WeberRawQuotientAffine WeberRawStateScale PrivateNormalizedRayAlgebra

theorem exists_classified_normalized_state (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
    ∀ D E : C(Iic (-κ), ℝ),
      (∀ x : Iic (-κ),
        HasDerivWithinAt (clamp D) (E x) (Iic (-κ)) (x : ℝ) ∧
        HasDerivWithinAt (clamp E)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * D x) (Iic (-κ)) (x : ℝ)) →
      Tendsto (fun x : Iic (-κ) => D x /
        (rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4)))
        (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) →
      ∀ (X : ℝ), κ ≤ X → ∀ q : C(Iic (-X), ℝ),
      IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)) →
      ∃ U : C(Iic (-X), ℝ × ℝ),
        rawSolution (ν : ℝ) q U ∧
        (∀ W : C(Iic (-X), ℝ × ℝ),
          (rawSolution (ν : ℝ) q W ∧
            Tendsto (fun x : Iic (-X) => (W x).1 / clamp D x)
              (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 1)) ↔ W = U) ∧
        (∀ W : C(Iic (-X), ℝ × ℝ), rawSolution (ν : ℝ) q W →
          ((∃ A : ℝ, Tendsto (fun x : Iic (-X) => (W x).1 / clamp D x)
            (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A)) ↔
              ∃! A : ℝ, W = A • U)) ∧
        (∀ x : Iic (-X), |(U x).1 / clamp D x - 1| ≤
          16 * (∫ t : ℝ in Iic (x : ℝ), (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) *
            exp (16 * ∫ t : ℝ in Iic (x : ℝ), (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|)) ∧
        (∀ W : C(Iic (-X), ℝ × ℝ), rawSolution (ν : ℝ) q W →
          (∃ A : ℝ, Tendsto (fun x : Iic (-X) => (W x).1 / clamp D x)
            (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A)) → W ≠ 0 →
          ∃! p : ℝ × C(Iic (-X), ℝ), p.1 ≠ 0 ∧
            Tendsto p.2 (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 0) ∧
            (∀ x : Iic (-X), (W x).1 = p.1 * clamp D x * (1 + p.2 x)) ∧
            (∀ x : Iic (-X), |p.2 x| ≤
              16 * (∫ t : ℝ in Iic (x : ℝ), (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) *
                exp (16 * ∫ t : ℝ in Iic (x : ℝ), (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|))) := by
  dsimp only
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
  intro D E hDE hnorm X hX q hq
  have hcomp := scalar_model_comparison ν D E hDE hnorm
  have hpos : ∀ y, 0 < D y := fun y => (hcomp y).2.1
  have hcutoffs := PrivateWeberModelCutoff.model_cutoff_estimates ν
  have hκone : 1 ≤ κ := hcutoffs.1
  have hcut : 2 * (ν : ℝ) ≤ κ ^ 2 := hcutoffs.2.2.1
  obtain ⟨w, U, hweq, hUform, hU, hUnorm, hUerr, _hwnorm⟩ :=
    WeberFiniteMassState.exists_normalized_state ν D E hDE hnorm X hX q hq
  have hUpos (x : Iic (-X)) : (U x).1 = clamp D x * w x := (hUform x).1
  have hscale (W : C(Iic (-X), ℝ × ℝ)) (hW : rawSolution (ν : ℝ) q W)
      (A : ℝ) (hA : Tendsto (fun x : Iic (-X) => (W x).1 / clamp D x)
        (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A)) : W = A • U :=
    eq_smul_of_finite_quotient ν.property hκone hcut hX D E hDE hcomp q hq
      w U hweq hU hUpos W hW hA
  refine ⟨U, hU, ?_, ?_, hUerr, ?_⟩
  · intro W
    constructor
    · rintro ⟨hW, hWnorm⟩
      simpa only [one_smul] using hscale W hW 1 hWnorm
    · intro he
      subst W
      exact ⟨hU, hUnorm⟩
  · intro W hW
    constructor
    · rintro ⟨A, hA⟩
      refine ⟨A, hscale W hW A hA, ?_⟩
      intro B hB
      exact scale_unique (fun x => clamp D x) U W hUnorm (hscale W hW A hA) hB
    · rintro ⟨A, hA, _hunique⟩
      exact ⟨A, scale_ratio_tendsto (fun x => clamp D x) U W hUnorm hA⟩
  · intro W hW hrec hWne
    obtain ⟨A, hA⟩ := hrec
    exact existsUnique_amplitude_error (fun x => clamp D x) (fun x => clamp_pos D hpos x)
      (fun x => 16 * (∫ t : ℝ in Iic (x : ℝ), (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) *
        exp (16 * ∫ t : ℝ in Iic (x : ℝ), (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|))
      w U W hUpos hUnorm hUerr (hscale W hW A hA) hWne

end GiantVortex.WeberRawClassification

end
