module

public import GiantVortex.FiniteWeberVolterraOperators

/-! The fixed-window action, kernel and operator depend only on the literal
coefficient values on that window; auxiliary extensions do not change them. -/

public section
open Set
namespace GiantVortex.FiniteWeberVolterra

theorem terminalKernel_congr_on {p q : ℝ → ℝ} {a b x s : ℝ}
    (hpq : EqOn p q (Icc a b)) (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    terminalKernel p a x s = terminalKernel q a x s := by
  have ha : ∀ y ∈ Icc a b, FiniteWeber.action p a y = FiniteWeber.action q a y :=
    fun y hy => intervalIntegral.integral_congr (fun t ht =>
      hpq ⟨(uIcc_of_le hy.1 ▸ ht).1, (uIcc_of_le hy.1 ▸ ht).2.trans hy.2⟩)
  simp only [terminalKernel, ha x hx, ha s hs, hpq hs]

theorem terminalOperator_congr {p q E F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hE : ContinuousOn E (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hp0 : ∀ s ∈ Icc a b, 0 < p s) (hq0 : ∀ s ∈ Icc a b, 0 < q s)
    (hpq : EqOn p q (Icc a b)) (hEF : EqOn E F (Icc a b)) :
    terminalOperator hab hp hE hp0 = terminalOperator hab hq hF hq0 := by
  refine ContinuousLinearMap.ext (fun v => ContinuousMap.ext (fun x => ?_))
  change terminalValue p E (intervalExtend hab v) a b x = terminalValue q F (intervalExtend hab v) a b x
  rw [terminalValue_eq_integral hp hE (continuous_intervalExtend hab v).continuousOn hp0 x.property,
    terminalValue_eq_integral hq hF (continuous_intervalExtend hab v).continuousOn hq0 x.property]
  apply intervalIntegral.integral_congr
  intro s hs
  have hsb : s ∈ Icc a b :=
    ⟨x.property.1.trans (uIcc_of_le x.property.2 ▸ hs).1, (uIcc_of_le x.property.2 ▸ hs).2⟩
  simp only [terminalKernel_congr_on hpq x.property hsb, hEF hsb]

end GiantVortex.FiniteWeberVolterra
end
