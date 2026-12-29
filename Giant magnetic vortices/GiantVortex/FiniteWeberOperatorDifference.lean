module

public import GiantVortex.FiniteWeberVolterraOperators
import Mathlib.Tactic.Ring

/-! A fixed-window kernel difference controls the norm of the actual terminal
Volterra operators on the same space of continuous functions. -/

public section
open Set MeasureTheory
namespace GiantVortex.FiniteWeberVolterra

theorem norm_terminalOperator_sub_le {a b δ : ℝ} {p q E F : ℝ → ℝ}
    (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hE : ContinuousOn E (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (hq0 : ∀ s ∈ Icc a b, 0 < q s)
    (hb : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
      |terminalKernel p a x s * E s - terminalKernel q a x s * F s| ≤ δ) :
    ‖terminalOperator hab hp hE hp0 - terminalOperator hab hq hF hq0‖ ≤ δ * (b - a) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ (sub_nonneg.mpr hab))
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hδ (sub_nonneg.mpr hab)) (norm_nonneg v))).mpr
  intro x
  have hv : ContinuousOn (intervalExtend hab v) (Icc a b) :=
    (continuous_intervalExtend hab v).continuousOn
  have hi (r G : ℝ → ℝ) (hr : ContinuousOn r (Icc a b)) (hG : ContinuousOn G (Icc a b))
      (hr0 : ∀ s ∈ Icc a b, 0 < r s) :
      IntervalIntegrable (fun s => terminalKernel r a x s * G s * intervalExtend hab v s) volume x b :=
    (((((continuousOn_terminalKernel hr hr0 x).mul hG).mul hv).mono
      (Icc_subset_Icc x.property.1 le_rfl)).intervalIntegrable_of_Icc x.property.2)
  change ‖terminalValue p E (intervalExtend hab v) a b x -
    terminalValue q F (intervalExtend hab v) a b x‖ ≤ _
  rw [terminalValue_eq_integral hp hE hv hp0 x.property,
    terminalValue_eq_integral hq hF hv hq0 x.property,
    ← intervalIntegral.integral_sub (hi p E hp hE hp0) (hi q F hq hF hq0)]
  have hint : ‖∫ s in (x : ℝ)..b,
      terminalKernel p a x s * E s * intervalExtend hab v s -
        terminalKernel q a x s * F s * intervalExtend hab v s‖ ≤ δ * ‖v‖ * |b - x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    have hs' : s ∈ Ioc (x : ℝ) b := by simpa only [uIoc_of_le x.property.2] using hs
    change |terminalKernel p a x s * E s * intervalExtend hab v s -
      terminalKernel q a x s * F s * intervalExtend hab v s| ≤ δ * ‖v‖
    rw [← sub_mul, abs_mul]
    exact mul_le_mul (hb x x.property s ⟨x.property.1.trans hs'.1.le, hs'.2⟩)
      (abs_intervalExtend_le hab v s) (abs_nonneg _) hδ
  exact hint.trans (calc
    δ * ‖v‖ * |b - x| = δ * ‖v‖ * (b - x) :=
      congrArg (fun z : ℝ => δ * ‖v‖ * z) (abs_of_nonneg (sub_nonneg.mpr x.property.2))
    _ ≤ δ * ‖v‖ * (b - a) := mul_le_mul_of_nonneg_left
      (sub_le_sub_left x.property.1 b) (mul_nonneg hδ (norm_nonneg v))
    _ = δ * (b - a) * ‖v‖ := by ring)

end GiantVortex.FiniteWeberVolterra
end
