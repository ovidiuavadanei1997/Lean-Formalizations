module

public import GiantVortex.Frozen.WeberModelScalarWellDefinedV1
public import GiantVortex.WeberRawClassification
public import GiantVortex.WeberGaussianSameState
public import GiantVortex.PrivatePositiveRayCompanion
public import GiantVortex.PrivateWeberLiteralDominantRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact private implementation of the public joint Weber matching type. -/

public section
open Set Filter MeasureTheory Asymptotics Real
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.Internal
open GiantVortex.WeberActualModelKernel GiantVortex.WeberRawQuotientAffine

-- Preserve the public named nondependent arguments in the two local signatures.
set_option linter.unusedVariables false in
theorem weber_matching_v1 (ν : Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ :=
      1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    let T : Set ℝ := Iic (-κ)
    let restrictScalar : ∀ (X Y : ℝ), X ≤ Y →
        C(Iic (-X), ℝ) → C(Iic (-Y), ℝ) :=
      fun X Y hXY f =>
        f.comp ⟨(fun x => ⟨(x : ℝ), le_trans x.property (neg_le_neg hXY)⟩),
          continuous_subtype_val.subtype_mk _⟩
    let restrictState : ∀ (X Y : ℝ), X ≤ Y →
        C(Iic (-X), ℝ × ℝ) → C(Iic (-Y), ℝ × ℝ) :=
      fun X Y hXY f =>
        f.comp ⟨(fun x => ⟨(x : ℝ), le_trans x.property (neg_le_neg hXY)⟩),
          continuous_subtype_val.subtype_mk _⟩
    let solution : ∀ (X : ℝ),
        C(Iic (-X), ℝ) → C(Iic (-X), ℝ × ℝ) → Prop :=
      fun X q U => ∀ x : Iic (-X),
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
          (U x).2 (Iic (-X)) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
          ((((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) + q x) * (U x).1)
          (Iic (-X)) (x : ℝ)
    let dOn : ∀ (D : C(T, ℝ)) (X : ℝ), κ ≤ X → C(Iic (-X), ℝ) :=
      fun D X hX => restrictScalar κ X hX D
    let recessive : ∀ (D : C(T, ℝ)) (X : ℝ), κ ≤ X →
        C(Iic (-X), ℝ × ℝ) → Prop :=
      fun D X hX U => ∃ A : ℝ,
        Tendsto (fun x : Iic (-X) => (U x).1 / dOn D X hX x)
          (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A)
    let mass : ∀ (X : ℝ), C(Iic (-X), ℝ) → Iic (-X) → ℝ :=
      fun X q x => ∫ t : ℝ in Iic (x : ℝ),
        (Real.sqrt (1 + t ^ 2))⁻¹ *
          |q ⟨min t (-X), min_le_right t (-X)⟩|
    0 < κ ∧
    ∃ D : C(T, ℝ),
    (∀ F : C(T, ℝ),
      ((∃ E : C(T, ℝ), ∀ x : T,
        HasDerivWithinAt
          (fun t : ℝ => F ⟨min t (-κ), min_le_right t (-κ)⟩)
          (E x) T (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => E ⟨min t (-κ), min_le_right t (-κ)⟩)
          (((x : ℝ) ^ 2 / 4 - (ν : ℝ) / 2) * F x) T (x : ℝ)) ∧
        Tendsto (fun x : T => F x /
          (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)))
          (comap (fun x : T => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ↔
        F = D) ∧
    (∀ x : T, 0 < D x) ∧
    ((fun x : T => D x /
        (Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1)
      =O[comap (fun x : T => (x : ℝ)) atBot]
        (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 2)) ∧
    ((fun x : T =>
        deriv (fun t : ℝ => D
          ⟨min t (-κ), min_le_right t (-κ)⟩) (x : ℝ) /
          D x - (a / (x : ℝ) - (x : ℝ) / 2))
      =O[comap (fun x : T => (x : ℝ)) atBot]
        (fun x : T => (1 : ℝ) / |(x : ℝ)| ^ 3)) ∧
    ∃ Cν : ℝ, 0 < Cν ∧
    ∃ B : ℝ → ℝ → ℝ,
      (∀ c Cq : ℝ, 0 < c → 0 < Cq → 0 < B c Cq) ∧
      ∀ (X : ℝ) (hX : κ ≤ X) (q : C(Iic (-X), ℝ)),
        IntegrableOn (fun t : ℝ =>
          (Real.sqrt (1 + t ^ 2))⁻¹ *
            |q ⟨min t (-X), min_le_right t (-X)⟩|) (Iic (-X)) →
        ∃ Uminus : C(Iic (-X), ℝ × ℝ),
          solution X q Uminus ∧
          (∀ W : C(Iic (-X), ℝ × ℝ),
            (solution X q W ∧
              Tendsto (fun x : Iic (-X) => (W x).1 / dOn D X hX x)
                (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ))) ↔
              W = Uminus) ∧
          (∀ W : C(Iic (-X), ℝ × ℝ), solution X q W →
            (recessive D X hX W ↔ ∃! A : ℝ, W = A • Uminus)) ∧
          (∀ x : Iic (-X),
            |(Uminus x).1 / dOn D X hX x - 1| ≤
              Cν * mass X q x * Real.exp (Cν * mass X q x)) ∧
          (∀ W : C(Iic (-X), ℝ × ℝ), solution X q W →
            recessive D X hX W → W ≠ 0 →
            ∃! p : ℝ × C(Iic (-X), ℝ),
              p.1 ≠ 0 ∧
              Tendsto p.2 (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 0) ∧
              (∀ x : Iic (-X),
                (W x).1 = p.1 * dOn D X hX x * (1 + p.2 x)) ∧
              (∀ x : Iic (-X), |p.2 x| ≤
                Cν * mass X q x * Real.exp (Cν * mass X q x))) ∧
          (∀ c Cq : ℝ, 0 < c → 0 < Cq →
            (∀ x : Iic (-X), |q x| ≤ Cq * Real.exp (-c * (x : ℝ) ^ 2)) →
            ∀ W : C(Iic (-X), ℝ × ℝ), solution X q W →
              recessive D X hX W → W ≠ 0 →
              ∃ A : ℝ, A ≠ 0 ∧
                Tendsto (fun x : Iic (-X) => (W x).1 / dOn D X hX x)
                  (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A) ∧
                (∀ᶠ x : Iic (-X) in comap (fun x : Iic (-X) => (x : ℝ)) atBot,
                  (W x).1 ≠ 0 ∧
                  |(W x).1 /
                      (A * Real.rpow |(x : ℝ)| a * Real.exp (-((x : ℝ) ^ 2) / 4)) - 1|
                    ≤ B c Cq / |(x : ℝ)| ^ 2 ∧
                  |(W x).2 / (W x).1 - (a / (x : ℝ) - (x : ℝ) / 2)|
                    ≤ B c Cq / |(x : ℝ)| ^ 3)) ∧
          ∃ (Y : ℝ) (hXY : X ≤ Y),
            (∀ x : Iic (-Y),
              0 < (restrictState X Y hXY Uminus x).1) ∧
            ∀ x0 : Iic (-Y), ∃ Uplus : C(Iic (-Y), ℝ × ℝ),
              solution Y (restrictScalar X Y hXY q) Uplus ∧
              (∀ x : Iic (-Y),
                (Uplus x).1 = (restrictState X Y hXY Uminus x).1 *
                  ∫ s : ℝ in (x0 : ℝ)..(x : ℝ),
                    ((Uminus ⟨min s (-X), min_le_right s (-X)⟩).1)⁻¹ ^ 2) ∧
              (∀ x : Iic (-Y),
                (restrictState X Y hXY Uminus x).1 * (Uplus x).2 -
                  (restrictState X Y hXY Uminus x).2 * (Uplus x).1 = 1) ∧
              (∀ W : C(Iic (-Y), ℝ × ℝ),
                solution Y (restrictScalar X Y hXY q) W →
                ∃! ab : ℝ × ℝ,
                  W = ab.1 • restrictState X Y hXY Uminus + ab.2 • Uplus) ∧
              (∀ c Cq : ℝ, 0 < c → 0 < Cq →
                (∀ x : Iic (-X), |q x| ≤ Cq * Real.exp (-c * (x : ℝ) ^ 2)) →
                ∀ᶠ x : Iic (-Y) in comap (fun x : Iic (-Y) => (x : ℝ)) atBot,
                  |(Uplus x).1 /
                    (-Real.rpow |(x : ℝ)| (-((ν : ℝ) + 1) / 2) *
                      Real.exp (((x : ℝ) ^ 2) / 4)) - 1| ≤
                    B c Cq / |(x : ℝ)| ^ 2) :=
by
  dsimp only
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + sqrt (2 * (ν : ℝ)) + 2 * sqrt |a * (a - 1)|
  obtain ⟨hκpos, ⟨D, hDraw, hDunique⟩, hDasym⟩ := weber_model_scalar_well_defined ν
  obtain ⟨E, hDE⟩ := hDraw.1
  have hnorm := hDraw.2
  obtain ⟨hDpos, hDvalue, hDlog⟩ := hDasym D hDraw
  refine ⟨hκpos, D, ?_, hDpos, hDvalue, hDlog, 16, by norm_num,
    (fun c Cq => WeberGaussianMass.matchingCoefficient (ν : ℝ) c Cq), ?_, ?_⟩
  · intro F
    constructor
    · intro hF
      exact hDunique F hF
    · intro hF
      subst F
      exact hDraw
  · intro c Cq hc hCq
    exact WeberGaussianMass.matchingCoefficient_pos ν.property hc hCq
  · intro X hX q hq
    change IntegrableOn (fun t : ℝ => (sqrt (1 + t ^ 2))⁻¹ * |clamp q t|) (Iic (-X)) at hq
    obtain ⟨U, hU, hNormalized, hClass, hError, hOmega⟩ :=
      WeberRawClassification.exists_classified_normalized_state ν D E hDE hnorm X hX q hq
    have hUnorm : Tendsto (fun x : Iic (-X) => (U x).1 / clamp D x)
        (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 1) :=
      ((hNormalized U).2 rfl).2
    obtain ⟨w, V, _hweq, hVform, hVraw, hVnorm, _hVerr, hNormW⟩ :=
      WeberFiniteMassState.exists_normalized_state ν D E hDE hnorm X hX q hq
    have hVU : V = U := (hNormalized V).1 ⟨hVraw, hVnorm⟩
    subst V
    let dR : C(Iic (-X), ℝ) := restrictContinuous (neg_le_neg hX) D
    have hdR (x : Iic (-X)) : dR x = clamp D x := by
      rw [clamp_apply D (x.property.trans (neg_le_neg hX))]
      rfl
    have hqMin (t : ℝ) : clamp q t = q ⟨min t (-X), min_le_right t (-X)⟩ := rfl
    have hGaussianU := WeberGaussianMass.same_state_gaussian_errors ν D E hDE hnorm
      X hX q w U hVform hError hNormW
    refine ⟨U, hU, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro W
      change (rawSolution (ν : ℝ) q W ∧ Tendsto (fun x : Iic (-X) => (W x).1 / dR x)
        (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 1)) ↔ W = U
      simpa only [hdR] using hNormalized W
    · intro W hW
      change (∃ A : ℝ, Tendsto (fun x : Iic (-X) => (W x).1 / dR x)
        (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A)) ↔ ∃! A : ℝ, W = A • U
      simpa only [hdR] using hClass W hW
    · intro x
      change |(U x).1 / dR x - 1| ≤ _
      simpa only [hdR, hqMin] using hError x
    · intro W hW hrec hWne
      have hrec' : ∃ A : ℝ, Tendsto (fun x : Iic (-X) => (W x).1 / clamp D x)
          (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A) := by
        change ∃ A : ℝ, Tendsto (fun x : Iic (-X) => (W x).1 / dR x)
          (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A) at hrec
        simpa only [hdR] using hrec
      change ∃! p : ℝ × C(Iic (-X), ℝ), p.1 ≠ 0 ∧
        Tendsto p.2 (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 0) ∧
        (∀ x : Iic (-X), (W x).1 = p.1 * dR x * (1 + p.2 x)) ∧
        (∀ x : Iic (-X), |p.2 x| ≤
          16 * (∫ t : ℝ in Iic (x : ℝ), (sqrt (1 + t ^ 2))⁻¹ * |q ⟨min t (-X), min_le_right t (-X)⟩|) *
            exp (16 * ∫ t : ℝ in Iic (x : ℝ), (sqrt (1 + t ^ 2))⁻¹ * |q ⟨min t (-X), min_le_right t (-X)⟩|))
      simpa only [hdR, hqMin] using hOmega W hW hrec' hWne
    · intro c Cq hc hCq hqG W hW hrec hWne
      have hrec' : ∃ A : ℝ, Tendsto (fun x : Iic (-X) => (W x).1 / clamp D x)
          (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A) := by
        change ∃ A : ℝ, Tendsto (fun x : Iic (-X) => (W x).1 / dR x)
          (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A) at hrec
        simpa only [hdR] using hrec
      obtain ⟨A, hscale, _hunique⟩ := (hClass W hW).1 hrec'
      have hAne : A ≠ 0 := by
        intro hA
        apply hWne
        simpa only [hA, zero_smul] using hscale
      refine ⟨A, hAne, ?_, ?_⟩
      · change Tendsto (fun x : Iic (-X) => (W x).1 / dR x)
          (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 A)
        simpa only [hdR] using
          PrivateNormalizedRayAlgebra.scale_ratio_tendsto (fun x => clamp D x) U W hUnorm hscale
      · let Eg := WeberGaussianMass.recessiveCoefficient (ν : ℝ) c Cq
        have hEg : 0 ≤ Eg := WeberGaussianMass.recessiveCoefficient_nonneg (ν : ℝ) hc hCq
        have hEB : Eg ≤ WeberGaussianMass.matchingCoefficient (ν : ℝ) c Cq := by
          change Eg ≤ 2 + 41 * Eg + 4 * (ν : ℝ)
          have hn : 0 ≤ 2 + 40 * Eg + 4 * (ν : ℝ) :=
            add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hEg))
              (mul_nonneg (by norm_num) ν.property.le)
          calc
            Eg ≤ Eg + (2 + 40 * Eg + 4 * (ν : ℝ)) := le_add_of_nonneg_right hn
            _ = 2 + 41 * Eg + 4 * (ν : ℝ) := by ring
        have hW1 (x : Iic (-X)) : (W x).1 = A * (U x).1 := by
          rw [hscale]
          simp only [ContinuousMap.smul_apply, Prod.smul_fst, smul_eq_mul]
        have hW2 (x : Iic (-X)) : (W x).2 = A * (U x).2 := by
          rw [hscale]
          simp only [ContinuousMap.smul_apply, Prod.smul_snd, smul_eq_mul]
        filter_upwards [hGaussianU c Cq hc hCq hqG] with x hx
        refine ⟨?_, ?_, ?_⟩
        · rw [hW1]
          exact mul_ne_zero hAne hx.1.ne'
        · have hcancel : (W x).1 /
              (A * (rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4))) =
              (U x).1 / (rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4)) := by
            rw [hW1]
            exact mul_div_mul_left _ _ hAne
          rw [mul_assoc, hcancel]
          exact hx.2.1.trans (div_le_div_of_nonneg_right hEB (sq_nonneg _))
        · have hcancel : (W x).2 / (W x).1 = (U x).2 / (U x).1 := by
            rw [hW1, hW2]
            exact mul_div_mul_left _ _ hAne
          rw [hcancel]
          exact hx.2.2.trans (div_le_div_of_nonneg_right hEB (pow_nonneg (abs_nonneg _) 3))
    · let p : ℝ → ℝ := fun t => t ^ 2 / 4 - (ν : ℝ) / 2 + clamp q t
      let uGlobal : ℝ → ℝ := fun t => (U ⟨min t (-X), min_le_right t (-X)⟩).1
      have huCont : Continuous uGlobal :=
        (U.continuous.comp ((continuous_id.min continuous_const).subtype_mk _)).fst
      have hUambient : Tendsto (fun t : ℝ => uGlobal t / clamp D t) atBot (𝓝 1) :=
        PrivateWeberRawUniqueness.normalization_to_ambient (fun x => (U x).1) (clamp D) hUnorm
      have hpos : ∀ᶠ t : ℝ in atBot, 0 < uGlobal t :=
        PrivateScalarRecessiveClassification.eventually_pos_of_ratio_one uGlobal (clamp D)
          (Eventually.of_forall (clamp_pos D hDpos)) hUambient
      have hUp : ∀ x : Iic (-X),
          HasDerivWithinAt
            (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).1)
            (U x).2 (Iic (-X)) (x : ℝ) ∧
          HasDerivWithinAt
            (fun t : ℝ => (U ⟨min t (-X), min_le_right t (-X)⟩).2)
            (p x * (U x).1) (Iic (-X)) (x : ℝ) := by
        intro x
        simpa only [p, clamp_apply q x.property] using hU x
      obtain ⟨Y, hXY, hYpositive, hCompanion⟩ :=
        PrivatePositiveRayCompanion.exists_positive_companion p U hUp hpos
      refine ⟨Y, hXY, hYpositive, ?_⟩
      intro x0
      obtain ⟨V, hV, hVliteral, hWronskian, hBasis⟩ := hCompanion x0
      have hqY (x : Iic (-Y)) : clamp q (x : ℝ) =
          restrictContinuous (neg_le_neg hXY) q x := by
        rw [clamp_apply q (x.property.trans (neg_le_neg hXY))]
        rfl
      refine ⟨V, ?_, hVliteral, hWronskian, ?_, ?_⟩
      · change rawSolution (ν : ℝ) (restrictContinuous (neg_le_neg hXY) q) V
        intro x
        simpa only [p, hqY] using hV x
      · intro W hW
        change rawSolution (ν : ℝ) (restrictContinuous (neg_le_neg hXY) q) W at hW
        apply hBasis W
        intro x
        simpa only [p, hqY] using hW x
      · intro c Cq hc hCq hqG
        let Eg := WeberGaussianMass.recessiveCoefficient (ν : ℝ) c Cq
        have hEg : 0 ≤ Eg := WeberGaussianMass.recessiveCoefficient_nonneg (ν : ℝ) hc hCq
        have hrelAmbient : ∀ᶠ t : ℝ in atBot,
            |uGlobal t / (rpow |t| a * exp (-(t ^ 2) / 4)) - 1| ≤ Eg / |t| ^ 2 := by
          filter_upwards [(PrivateRawRayQuotient.clamp_tendsto_atBot (-X)).eventually
            (hGaussianU c Cq hc hCq hqG), eventually_le_atBot (-X)] with t ht htx
          simpa only [uGlobal, min_eq_left htx] using ht.2.1
        have hrelY : ∀ᶠ x : Iic (-Y) in comap (fun x : Iic (-Y) => (x : ℝ)) atBot,
            |uGlobal x / (rpow |(x : ℝ)| a * exp (-((x : ℝ) ^ 2) / 4)) - 1| ≤
              Eg / |(x : ℝ)| ^ 2 := tendsto_comap.eventually hrelAmbient
        have hUGlobal (x : Iic (-Y)) : uGlobal (x : ℝ) =
            (restrictContinuous (neg_le_neg hXY) U x).1 := by
          change (U ⟨min (x : ℝ) (-X), min_le_right (x : ℝ) (-X)⟩).1 =
            (U ⟨(x : ℝ), x.property.trans (neg_le_neg hXY)⟩).1
          simp only [min_eq_left (x.property.trans (neg_le_neg hXY))]
        have huPosY : ∀ t ∈ Iic (-Y), 0 < uGlobal t := by
          intro t ht
          rw [hUGlobal ⟨t, ht⟩]
          exact hYpositive ⟨t, ht⟩
        have hκone : 1 ≤ κ := (PrivateWeberModelCutoff.model_cutoff_estimates ν).1
        have hYpos : 0 < Y := zero_lt_one.trans_le ((hκone.trans hX).trans hXY)
        have hDominant := PrivateGaussianLiteralDominant.literal_weber_dominant_error_bound_on_ray
          (ν : ℝ) Eg ν.property hEg (-Y) (neg_neg_of_pos hYpos) uGlobal
          huCont.continuousOn huPosY hrelY x0
        filter_upwards [hDominant] with x hx
        rw [hVliteral x, ← hUGlobal x]
        simpa only [WeberGaussianMass.matchingCoefficient, Eg, uGlobal, neg_div,
          Real.rpow_eq_pow] using hx

end GiantVortex.Internal

end
