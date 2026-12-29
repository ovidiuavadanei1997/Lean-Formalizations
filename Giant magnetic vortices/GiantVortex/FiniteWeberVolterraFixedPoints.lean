module

public import GiantVortex.FiniteWeberVolterraOperators
public import GiantVortex.LinearAffineFixedPoint
import Mathlib.Tactic.Linarith

public section

open Set MeasureTheory
open GiantVortex.LinearAffineFixedPoint

namespace GiantVortex.FiniteWeberVolterra

theorem exists_small_operator_fixedPoint {a b δ : ℝ} (hab : a ≤ b) (hδ : δ ≤ 1)
    (T : C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ)) (hT : ‖T‖ ≤ δ / 2) :
    ∃ w : C(Icc a b, ℝ), w = T (1 + w) ∧ ‖w‖ ≤ δ := by
  let : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  have hhalf : ‖T‖ ≤ 1 / 2 := hT.trans (div_le_div_of_nonneg_right hδ zero_le_two)
  obtain ⟨w, hw, _⟩ := existsUnique_affine_fixedPoint T (T 1) hhalf
  have hn := norm_affine_fixedPoint_le T (T 1) w hhalf hw
  have hT1 : ‖T 1‖ ≤ δ / 2 := by
    simpa only [norm_one, mul_one] using T.le_of_opNorm_le hT (1 : C(Icc a b, ℝ))
  refine ⟨w, ?_, ?_⟩
  · simpa only [map_add] using hw
  linarith

theorem exists_terminal_fixedPoint {a b δ : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (hδ : δ ≤ 1)
    (hmass : (∫ s in a..b, |E s| / p s) ≤ δ) :
    ∃ ω : ℝ → ℝ, ContinuousOn ω (Icc a b) ∧
      (∀ x ∈ Icc a b, ω x = terminalValue p E (fun s => 1 + ω s) a b x) ∧
      (∀ x ∈ Icc a b, |ω x| ≤ δ) := by
  obtain ⟨w, hw, hwn⟩ := exists_small_operator_fixedPoint hab hδ
    (terminalOperator hab hp hE hp0)
    ((norm_terminalOperator_le hab hp hE hp0).trans
      (div_le_div_of_nonneg_right hmass zero_le_two))
  refine ⟨intervalExtend hab w, (continuous_intervalExtend hab w).continuousOn, ?_,
    fun x _ => (abs_intervalExtend_le hab w x).trans hwn⟩
  intro x hx
  rw [intervalExtend_apply hab w hx]
  exact congrArg (fun v : C(Icc a b, ℝ) => v ⟨x, hx⟩) hw

theorem exists_initial_fixedPoint {a b δ : ℝ} {p E : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (hδ : δ ≤ 1)
    (hmass : (∫ s in a..b, |E s| / p s) ≤ δ) :
    ∃ ω : ℝ → ℝ, ContinuousOn ω (Icc a b) ∧
      (∀ x ∈ Icc a b, ω x = initialValue p E (fun s => 1 + ω s) a x) ∧
      (∀ x ∈ Icc a b, |ω x| ≤ δ) := by
  obtain ⟨w, hw, hwn⟩ := exists_small_operator_fixedPoint hab hδ
    (initialOperator hab hp hE hp0)
    ((norm_initialOperator_le hab hp hE hp0).trans
      (div_le_div_of_nonneg_right hmass zero_le_two))
  refine ⟨intervalExtend hab w, (continuous_intervalExtend hab w).continuousOn, ?_,
    fun x _ => (abs_intervalExtend_le hab w x).trans hwn⟩
  intro x hx
  rw [intervalExtend_apply hab w hx]
  exact congrArg (fun v : C(Icc a b, ℝ) => v ⟨x, hx⟩) hw

end GiantVortex.FiniteWeberVolterra

end
