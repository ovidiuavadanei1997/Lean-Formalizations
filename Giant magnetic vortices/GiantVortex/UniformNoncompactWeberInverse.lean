module

public import GiantVortex.GaussianScalarHalfLine
public import GiantVortex.WeberNoncompactUniqueness
public import GiantVortex.UniformNormalizedWeberModel
import Mathlib.Tactic.FieldSimp

/-! Actual noncompact Weber inverses, with constants uniform in the model parameter. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex
open ScalarHalfLine ScalarReductionOfOrder

/-- The actual Weber producer discharges every frame estimate and every convergence
premise of the noncompact construction. Competitors need only value decay. -/
theorem exists_uniform_noncompact_weber_inverse {m p : ℝ} (hm : 0 < m) (hp : 0 ≤ p) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ c L : ℝ, 0 < c ∧ 0 < L ∧
      ∀ K : ℝ, K₀ ≤ K → ∀ ν : ℝ, m ≤ ν → ν ≤ 2 →
      ∃ d dp : ℝ → ℝ, d K = 1 ∧ (∀ x ∈ Ici K, 0 < d x) ∧
        (∀ x ∈ Ici K, HasDerivAt d (dp x) x ∧
          HasDerivAt dp ((ν ^ 2 * x ^ 2 - ν ^ 2) * d x) x) ∧
        Tendsto d atTop (𝓝 0) ∧
        ∀ F : ℝ → ℝ, ContinuousOn F (Ici K) → ∀ A : ℝ, 0 ≤ A →
          (∀ s ∈ Ici K,
            |F s| ≤ A * ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2)))) →
          let u := response d (companion d K) F K
          let v := responseJet d dp (companion d K) (companionJet d dp K) F K
          ∃ ha : -1 < K, ∃ z : HalfLineC1.Jet K (HalfLineGaussian.weight ha c p)
              (HalfLineGaussian.derivativeWeight ha c p),
            IntegrableOn (fun s => d s * F s) (Ici K) ∧
            (∀ x : Ici K, HalfLineC1.value z x = u x ∧ HalfLineC1.velocity z x = v x) ∧
            ‖z‖ ≤ (L / K) * A ∧ u K = 0 ∧
            (∀ x ∈ Ici K, HasDerivWithinAt u (v x) (Ici K) x ∧
              HasDerivWithinAt v ((ν ^ 2 * x ^ 2 - ν ^ 2) * u x + F x) (Ici K) x) ∧
            Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
            (∀ U Up : ℝ → ℝ, U K = 0 → Tendsto U atTop (𝓝 0) →
              (∀ x ∈ Ici K, HasDerivWithinAt U (Up x) (Ici K) x ∧
                HasDerivWithinAt Up ((ν ^ 2 * x ^ 2 - ν ^ 2) * U x + F x) (Ici K) x) →
              ∀ x ∈ Ici K, U x = u x ∧ Up x = v x) := by
  obtain ⟨K₁, hK₁, B, hB, hmodel⟩ := exists_uniform_normalized_weber_model hm
  let c := m / 16
  have hc : 0 < c := div_pos hm (by norm_num)
  refine ⟨max K₁ (2 * p / c), hK₁.trans (le_max_left _ _), c,
    8 * (1 / (2 * c) + B / (2 * c) + (B / (2 * c) + 1)) / c, hc, by positivity, ?_⟩
  intro K hK ν hmν hν2
  have hK1 : 1 ≤ K := hK₁.trans ((le_max_left _ _).trans hK)
  have hcut : p ≤ (c / 2) * K ^ 2 := by
    nlinarith only [(div_le_iff₀ hc).mp ((le_max_right _ _).trans hK),
      mul_nonneg hc.le (mul_nonneg (zero_le_one.trans hK1) (sub_nonneg.mpr hK1))]
  obtain ⟨d, dp, hdc, _hdpc, hdK, hdlim, hs, hr⟩ := hmodel ν hmν hν2 K ((le_max_left _ _).trans hK)
  have hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x,
      d s / d x ≤ Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)) := by
    simpa only [show 2 * c = m / 8 by dsimp only [c]; ring] using hr
  have hjet : ∀ x ∈ Ici K, |dp x| ≤ B * (1 + x) * d x := fun x hx =>
    (div_le_iff₀ (hs x hx).1).mp (by simpa only [abs_div, abs_neg, abs_of_pos (hs x hx).1]
      using (hs x hx).2.2.2.2)
  refine ⟨d, dp, hdK, fun x hx => (hs x hx).1,
    fun x hx => ⟨(hs x hx).2.1, (hs x hx).2.2.1⟩, hdlim, ?_⟩
  intro F hFc A hA hF
  obtain ⟨z, hz, hn, huK, hj, hulim, hvlim⟩ := exists_scalar_response_jet hK1 hc hp hcut hB.le hA
    (fun x hx => (hs x hx).2.1.hasDerivWithinAt)
    (fun x hx => (hs x hx).2.2.1.hasDerivWithinAt) hdK (fun x hx => (hs x hx).1)
    hratio hjet hFc hF
  refine ⟨by linarith only [hK1], z,
    integrable_model_mul_forcing hK1 hc hcut hdc.continuousOn hdK (fun x hx => (hs x hx).1)
      (hratio K le_rfl) hFc hF, hz, hn, huK, hj, hulim, hvlim, ?_⟩
  exact fun U Up hUK hUlim hU => weber_forced_unique (sq_pos_of_pos (hm.trans_le hmν))
    (fun x hx => ⟨(hs x hx).2.1.hasDerivWithinAt, (hs x hx).2.2.1.hasDerivWithinAt⟩)
    (fun x hx => (hs x hx).1) hdlim hU hj (hUK.trans huK.symm) hUlim hulim

end GiantVortex
end
