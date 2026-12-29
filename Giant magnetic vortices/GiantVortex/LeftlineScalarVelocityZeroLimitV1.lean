module

public import GiantVortex.LeftlineODEVelocityContinuityV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.LeftlineScalarVelocityZeroLimitV1

open WeberActualModelKernel LeftlineODEVelocityContinuityV1

/-- Two genuine scalar jets, position tending to zero and second forcing
tending to zero force the actual velocity to tend to zero. The proof uses
actual finite integrability before comparing the unit-interval integral. -/
theorem velocity_tendsto_zero_of_position_and_forcing {c : ℝ}
    (u v f : C(Iic c, ℝ))
    (hu : ∀ x : Iic c, HasDerivWithinAt (clamp u) (v x) (Iic c) (x : ℝ))
    (hv : ∀ x : Iic c, HasDerivWithinAt (clamp v) (f x) (Iic c) (x : ℝ))
    (hu0 : Tendsto (clamp u) atBot (𝓝 0))
    (hf0 : Tendsto (clamp f) atBot (𝓝 0)) :
    Tendsto (clamp v) atBot (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hUsmall : ∀ᶠ x : ℝ in atBot, |clamp u x| < δ := by
    simpa only [dist_zero_right, Real.norm_eq_abs] using (Metric.tendsto_nhds.mp hu0 δ hδ)
  have hFsmall : ∀ᶠ x : ℝ in atBot, |clamp f x| < δ := by
    simpa only [dist_zero_right, Real.norm_eq_abs] using (Metric.tendsto_nhds.mp hf0 δ hδ)
  obtain ⟨Tu, hTu⟩ := eventually_atBot.mp hUsmall
  obtain ⟨Tf, hTf⟩ := eventually_atBot.mp hFsmall
  filter_upwards [eventually_le_atBot (min c (min Tu Tf))] with y hy
  have hyc : y ≤ c := hy.trans (min_le_left _ _)
  have hyTu : y ≤ Tu := hy.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hyTf : y ≤ Tf := hy.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hprev : y - 1 ≤ c := by linarith only [hyc]
  have hprevTu : y - 1 ≤ Tu := by linarith only [hyTu]
  have hUy : |clamp u y| < δ := hTu y hyTu
  have hUprev : |clamp u (y - 1)| < δ := hTu (y - 1) hprevTu
  let K : ℝ → ℝ := fun t => (t - (y - 1)) * clamp f t
  have hK : Continuous K :=
    (continuous_id.sub continuous_const).mul (clamp_continuous f)
  have hiK : IntervalIntegrable K volume (y - 1) y := hK.intervalIntegrable (μ := volume) _ _
  have hab : y - 1 ≤ y := by linarith
  have hbound : ∀ t ∈ Icc (y - 1) y, ‖K t‖ ≤ δ := by
    intro t ht
    have h0 : 0 ≤ t - (y - 1) := sub_nonneg.mpr ht.1
    have h1 : t - (y - 1) ≤ 1 := by linarith only [ht.2]
    have hft : |clamp f t| < δ := hTf t (ht.2.trans hyTf)
    dsimp only [K]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    calc
      (t - (y - 1)) * |clamp f t| ≤ 1 * |clamp f t| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ δ := by rw [one_mul]; exact hft.le
  have hInt : ‖∫ t : ℝ in (y - 1)..y, K t‖ ≤ δ := by
    calc
      ‖∫ t : ℝ in (y - 1)..y, K t‖ ≤ ∫ t : ℝ in (y - 1)..y, ‖K t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ _t : ℝ in (y - 1)..y, δ :=
        intervalIntegral.integral_mono_on hab hiK.norm intervalIntegrable_const hbound
      _ = δ := by
        rw [intervalIntegral.integral_const, show y - (y - 1) = 1 by ring, one_smul]
  have hId : clamp v y = clamp u y - clamp u (y - 1) + ∫ t : ℝ in (y - 1)..y, K t := by
    rw [clamp_apply v hyc, clamp_apply u hyc, clamp_apply u hprev]
    exact velocity_eq_backward_difference_plus_integral u v f hu hv ⟨y, mem_Iic.mpr hyc⟩
  have hvbound : |clamp v y| ≤ |clamp u y| + |clamp u (y - 1)| + δ := by
    rw [hId]
    calc
      |clamp u y - clamp u (y - 1) + ∫ t : ℝ in (y - 1)..y, K t| ≤
          |clamp u y - clamp u (y - 1)| + |∫ t : ℝ in (y - 1)..y, K t| := abs_add_le _ _
      _ ≤ (|clamp u y| + |clamp u (y - 1)|) + δ :=
        add_le_add (abs_sub _ _) (by simpa only [Real.norm_eq_abs] using hInt)
  rw [dist_zero_right, Real.norm_eq_abs]
  refine hvbound.trans_lt ?_
  dsimp only [δ] at hUy hUprev ⊢
  linarith only [hUy, hUprev, hε]

end GiantVortex.LeftlineScalarVelocityZeroLimitV1

end
