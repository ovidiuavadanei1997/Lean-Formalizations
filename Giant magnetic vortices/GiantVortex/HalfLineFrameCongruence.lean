module

public import GiantVortex.NormalizedWeberFrameUniqueness
public import GiantVortex.ScalarHalfLineGreenCalculus

/-! Half-line frames and their literal Green responses depend only on ray values. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarHalfLine
open ScalarReductionOfOrder

theorem companion_eqOn {K : ℝ} {d e : ℝ → ℝ} (h : EqOn d e (Ici K)) :
    EqOn (companion d K) (companion e K) (Ici K) := by
  intro x hx
  unfold companion
  rw [h hx]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  exact congrArg (fun t:ℝ => (t^2)⁻¹) (h ((uIcc_of_le hx ▸ hs).1))

theorem response_eqOn {K : ℝ} {d e ell m F G : ℝ → ℝ}
    (hd : EqOn d e (Ici K)) (he : EqOn ell m (Ici K)) (hF : EqOn F G (Ici K)) :
    EqOn (response d ell F K) (response e m G K) (Ici K) := by
  intro x hx
  unfold response
  rw [hd hx, he hx]
  have hi : (∫ s in K..x, ell s*F s) = ∫ s in K..x, m s*G s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hsK : K ≤ s := (uIcc_of_le hx ▸ hs).1
    exact congrArg₂ (fun u v:ℝ => u*v) (he hsK) (hF hsK)
  have ht : (∫ s in Ici x, d s*F s) = ∫ s in Ici x, e s*G s :=
    setIntegral_congr_fun measurableSet_Ici (fun s hs =>
      congrArg₂ (fun u v:ℝ => u*v) (hd (hx.trans hs)) (hF (hx.trans hs)))
  rw [hi, ht]

theorem normalized_response_eqOn {K : ℝ} {d e F : ℝ → ℝ}
    (h : EqOn d e (Ici K)) :
    EqOn (response d (companion d K) F K) (response e (companion e K) F K) (Ici K) :=
  response_eqOn h (companion_eqOn h) (fun _ _ => rfl)

end GiantVortex.ScalarHalfLine
end
