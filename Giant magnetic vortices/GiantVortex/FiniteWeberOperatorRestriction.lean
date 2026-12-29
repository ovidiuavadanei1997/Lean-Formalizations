module

public import GiantVortex.FiniteWeberVolterraOperators

/-! A terminal operator applied to a restriction uses the original function
on its fixed window; clamping outside that window has no effect. -/

public section
open Set
namespace GiantVortex.FiniteWeberVolterra

theorem terminalOperator_restrict_apply {a b : ℝ} {p E f : ℝ → ℝ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b))
    (hE : ContinuousOn E (Icc a b)) (hp0 : ∀ s ∈ Icc a b, 0 < p s)
    (hf : ContinuousOn f (Icc a b)) (x : Icc a b) :
    terminalOperator hab hp hE hp0 ⟨fun s => f s, hf.domRestrict⟩ x =
      terminalValue p E f a b x := by
  change terminalValue p E
    (intervalExtend hab ⟨fun s => f s, hf.domRestrict⟩) a b x = _
  rw [terminalValue_eq_integral hp hE (continuous_intervalExtend hab _).continuousOn hp0 x.property,
    terminalValue_eq_integral hp hE hf hp0 x.property]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc a b :=
    ⟨x.property.1.trans (uIcc_of_le x.property.2 ▸ hs).1, (uIcc_of_le x.property.2 ▸ hs).2⟩
  dsimp only
  rw [intervalExtend_apply hab _ hs']
  rfl

end GiantVortex.FiniteWeberVolterra
end
