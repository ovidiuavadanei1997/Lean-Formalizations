module

public import GiantVortex.ScalarMixedConjugationBound
public import GiantVortex.ContinuousIntervalMagneticWeightedBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two literal finite Green operators have a common bound at any
admissible Gaussian rate. The scalar estimate is rerun at that rate. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

theorem exists_common_finite_green_bound {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ K T R : ℝ, ∀ V d dp : ℝ → ℝ,
      ∀ hKT : K < T, ∀ hTR : T < R, ∀ hK : 1 ≤ K, 2 * T ≤ R →
      (∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x) →
      (∀ x ∈ Icc K T, HasDerivWithinAt dp (V x * d x) (Icc K T) x) →
      (∀ x ∈ Icc K T, 0 < d x) →
      (∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
        d s / d x ≤ Real.exp (-(4 * c) * (s ^ 2 - x ^ 2))) →
      (∀ x ∈ Icc K T, |dp x| ≤ B * (1 + x) * d x) →
      let ha : -1 < K := by linarith only [hK]
      ∃ S Shat M : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
        (∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
          value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x) ∧
        (∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
          (∀ x : Icc K T, Fhalf x = (R - x) ^ (1 / 2 : ℝ) * F x) ∧
          ∀ x : Icc K T, value (Shat F) x = (R - x) ^ (-1 / 2 : ℝ) * value (S Fhalf) x) ∧
        (∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
          value (M F) x = ∫ s in (x : ℝ)..T,
            ((s - x) - (s - x) ^ 2 / (2 * (R - x))) * IccExtend hKT.le F s) ∧
        ∀ p : ℝ, 0 ≤ p → p ≤ (c / 2) * K ^ 2 → ∀ F : C(Icc K T, ℝ),
          IntervalGaussian.jetNorm ha c p (Shat F) ≤ L / K * IntervalGaussian.sourceNorm ha c p F ∧
          IntervalGaussian.jetNorm ha c p (M F) ≤ L / K * IntervalGaussian.sourceNorm ha c p F := by
  let C := 1 / (4 * c) + B / (4 * c) + (B / (4 * c) + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨max (32 * C / c) (8 / c ^ 2 + 2 / c),
    (div_pos (mul_pos (by norm_num) hC) hc).trans_le (le_max_left _ _), ?_⟩
  intro K T R V d dp hKT hTR hK hhalf hd hdp hpos hratio hjet ha
  have hne : ∀ x ∈ Icc K T, d x ≠ 0 := fun x hx => (hpos x hx).ne'
  obtain ⟨S, hS⟩ := ContinuousIntervalMixedInverse.exists_literalOperator hKT
    (fun x hx => (hd x hx).continuousWithinAt) (fun x hx => (hdp x hx).continuousWithinAt)
    (continuousOn_companion hd hne) (continuousOn_companionJet hd hdp hne) hd
    (fun x hx => hasDerivWithinAt_companion hd hne hx)
  obtain ⟨Shat, hShat, hbound⟩ := ScalarMixedConjugationBound.of_literal_formula
    hKT hK hhalf hc hB hd hdp hpos hratio hjet S (fun F => (hS F).1)
  refine ⟨S, Shat, ContinuousIntervalGaugeResponse.linearMap hKT hTR,
    fun F => (hS F).1, hShat, ContinuousIntervalGaugeResponse.value_linearMap hKT hTR, ?_⟩
  intro p hp hcut F
  have hcutS : p ≤ c * K ^ 2 := hcut.trans
    (mul_le_mul_of_nonneg_right (half_le_self hc.le) (sq_nonneg K))
  have hcoefS : 32 * C / (c * K) ≤ max (32 * C / c) (8 / c ^ 2 + 2 / c) / K := by
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hK)
  have hcoefM : (8 / c ^ 2 + 2 / c) / K ≤ max (32 * C / c) (8 / c ^ 2 + 2 / c) / K :=
    div_le_div_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hK)
  exact ⟨((hbound p hp hcutS F).1).trans (mul_le_mul_of_nonneg_right hcoefS
      (IntervalGaussian.sourceNorm_nonneg ha c p F)),
    (MagneticWeighted.gauge_jetNorm_le hKT hTR hK hc hcut F).trans
      (mul_le_mul_of_nonneg_right hcoefM (IntervalGaussian.sourceNorm_nonneg ha c p F))⟩

end GiantVortex.NonlinearLeft
end
