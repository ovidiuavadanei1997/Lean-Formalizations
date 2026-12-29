module

public import GiantVortex.ScalarMixedEndpointControl
public import GiantVortex.ScalarMixedRankOneWeighted
public import GiantVortex.ScalarMixedGaussianWeightedBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Construction and quantitative comparison of the adjusted limiting scalar inverse. -/

noncomputable section
public section
open Set
namespace GiantVortex.ScalarMixedComparisonEndpoint
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus ContinuousIntervalMixedInverse

theorem exists_adjusted_model {K T c B σ : ℝ} {V d dp : ℝ → ℝ}
    (hKT : K < T) (hK : 1 ≤ K) (hc : 0 < c) (hB : 0 ≤ B)
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x * d x) (Icc K T) x)
    (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (hratio : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      d s / d x ≤ Real.exp (-(4 * c) * (s ^ 2 - x ^ 2)))
    (hjet : ∀ x ∈ Icc K T, |dp x| ≤ B * (1 + x) * d x)
    (hsmall : |σ * d T * companion d K T| ≤ 1 / 2)
    (Sm : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hSm : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (Sm F) x = response d (companion d K) (IccExtend hKT.le F) K T x) :
    let ε := -σ * d T ^ 2 / (1 + σ * d T * companion d K T)
    let r := fun x => d x + ε * companion d K x
    let rp := fun x => dp x + ε * companionJet d dp K x
    let H := 4 * (1 / (2 * c)) * (1 / (2 * c) + (B / (2 * c) + 1)) / c
    ∃ A : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
      (∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
        value (A F) x = response r (companion d K) (IccExtend hKT.le F) K T x) ∧
      (∀ F : C(Icc K T, ℝ),
        (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity (A F) x) ∧
          ∀ x : Icc K T, HasDerivWithinAt g (V x * value (A F) x + F x) (Icc K T) (x : ℝ)) ∧
        value (A F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧
        value (A F) ⟨T, hKT.le, le_rfl⟩ * rp T - velocity (A F) ⟨T, hKT.le, le_rfl⟩ * r T = 0) ∧
      (∀ p q : ℝ, 0 ≤ p → p ≤ q → p + 1 ≤ 6 * c * K ^ 2 →
        ∀ F : C(Icc K T, ℝ),
          IntervalGaussian.jetNorm (by linarith only [hK]) c q (A F - Sm F) ≤
            H * |σ| / (1 + T) ^ 2 * IntervalGaussian.sourceNorm (by linarith only [hK]) c p F) := by
  have hne : ∀ x ∈ Icc K T, d x ≠ 0 := fun x hx => (hpos x hx).ne'
  have hdc : ContinuousOn d (Icc K T) := fun x hx => (hd x hx).continuousWithinAt
  have hdpc : ContinuousOn dp (Icc K T) := fun x hx => (hdp x hx).continuousWithinAt
  let ε := -σ * d T ^ 2 / (1 + σ * d T * companion d K T)
  let dJ := ofFunctions d dp hdc hdpc hd
  let ellJ := ofFunctions (companion d K) (companionJet d dp K) (continuousOn_companion hd hne) (continuousOn_companionJet hd hdp hne) (fun _ hx => hasDerivWithinAt_companion hd hne hx)
  obtain ⟨A, hA⟩ := ScalarMixedEndpointControl.exists_adjusted_inverse hKT hd hdp hpos hsmall
  have hSmeq : Sm = mixedIntegralOperator hKT dJ ellJ := eq_mixedIntegralOperator_of_values hKT hdc hdpc (continuousOn_companion hd hne) (continuousOn_companionJet hd hdp hne) hd (fun _ hx => hasDerivWithinAt_companion hd hne hx) Sm hSm
  have hAeq : A = mixedIntegralOperator hKT (dJ + ε • ellJ) ellJ := by
    apply LinearMap.ext
    intro F
    apply ext_value hKT
    intro x
    change value (A F) x = response (IccExtend hKT.le (value (dJ + ε • ellJ))) (IccExtend hKT.le (value ellJ)) (IccExtend hKT.le F) K T x
    exact ((hA F).1 x).trans (response_congr_frame x.property (fun y hy => by rw [IccExtend_of_mem hKT.le (value (dJ + ε • ellJ)) hy]; rfl) (fun y hy => by rw [IccExtend_of_mem hKT.le (value ellJ) hy]; rfl))
  have hr : ∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s → d s / d x ≤ 1 * Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)) := fun x hx s hs hxs => (hratio x hx s hs hxs).trans (by simpa only [one_mul] using ScalarMixedGaussianWeightedBound.exp_rate_mono (by linarith only [hc] : 2 * c ≤ 4 * c) ((zero_le_one.trans hK).trans hx.1) hxs)
  have heps : |ε| ≤ 2 * |σ| * d T ^ 2 := (ScalarMixedEndpointControl.terminal_control (hpos T ⟨hKT.le, le_rfl⟩) hsmall).2.2.2.2.2
  refine ⟨A, fun F => (hA F).1, fun F => ⟨(hA F).2.2.2.1, (hA F).2.2.2.2.1, (hA F).2.2.2.2.2.1⟩, ?_⟩
  intro p q hp hpq hcut F
  rw [hAeq, hSmeq]
  simpa only [one_pow, mul_one, one_mul] using
    ScalarMixedRankOneWeighted.companion_adjustment_jetNorm_le hKT hK hc hp hpq hcut zero_le_one hB
      hdc hpos hr hjet heps dJ ellJ (fun _ => rfl) (fun _ => rfl) F

end GiantVortex.ScalarMixedComparisonEndpoint
end
