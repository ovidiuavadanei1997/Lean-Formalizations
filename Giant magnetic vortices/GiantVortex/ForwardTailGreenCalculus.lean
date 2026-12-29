module

public import GiantVortex.MagneticHalfLineCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Generic two-mode forward tail calculus on a closed ray. All hypotheses
concern scalar functions and actual integrable forcing terms. -/

public section
open Set MeasureTheory
namespace GiantVortex.ForwardTailGreen

/-- The diagonal terms cancel in the derivative of a two-mode tail response. -/
theorem hasDerivWithinAt_response {K x : ℝ} {f fp g gp a b : ℝ → ℝ}
    (hf : HasDerivWithinAt f (fp x) (Ici K) x)
    (hg : HasDerivWithinAt g (gp x) (Ici K) x)
    (ha : ContinuousOn a (Ici K)) (hb : ContinuousOn b (Ici K))
    (hia : IntegrableOn a (Ici K)) (hib : IntegrableOn b (Ici K))
    (hcancel : f x * a x = g x * b x) (hx : K ≤ x) :
    HasDerivWithinAt
      (fun y => f y * (∫ s in Ici y, a s) - g y * (∫ s in Ici y, b s))
      (fp x * (∫ s in Ici x, a s) - gp x * (∫ s in Ici x, b s))
      (Ici K) x := by
  apply ((hf.mul (MagneticHalfLine.tail_hasDerivWithinAt ha hia hx)).sub
    (hg.mul (MagneticHalfLine.tail_hasDerivWithinAt hb hib hx))).congr_deriv
  linear_combination -hcancel

/-- The derivative of the first response jet retains its exact boundary term. -/
theorem hasDerivWithinAt_responseJet {K x : ℝ} {fp fpp gp gpp a b : ℝ → ℝ}
    (hfp : HasDerivWithinAt fp (fpp x) (Ici K) x)
    (hgp : HasDerivWithinAt gp (gpp x) (Ici K) x)
    (ha : ContinuousOn a (Ici K)) (hb : ContinuousOn b (Ici K))
    (hia : IntegrableOn a (Ici K)) (hib : IntegrableOn b (Ici K))
    (hx : K ≤ x) :
    HasDerivWithinAt
      (fun y => fp y * (∫ s in Ici y, a s) - gp y * (∫ s in Ici y, b s))
      (fpp x * (∫ s in Ici x, a s) - gpp x * (∫ s in Ici x, b s) +
        gp x * b x - fp x * a x) (Ici K) x := by
  apply ((hfp.mul (MagneticHalfLine.tail_hasDerivWithinAt ha hia hx)).sub
    (hgp.mul (MagneticHalfLine.tail_hasDerivWithinAt hb hib hx))).congr_deriv
  ring

/-- A nonzero Wronskian gives the forcing term in the second response derivative. -/
theorem hasDerivWithinAt_responseJet_of_ode
    {K x : ℝ} {f fp g gp a b P Q F w : ℝ → ℝ}
    (hfp : HasDerivWithinAt fp (P x * fp x + Q x * f x) (Ici K) x)
    (hgp : HasDerivWithinAt gp (P x * gp x + Q x * g x) (Ici K) x)
    (ha : ContinuousOn a (Ici K)) (hb : ContinuousOn b (Ici K))
    (hia : IntegrableOn a (Ici K)) (hib : IntegrableOn b (Ici K))
    (haF : a x = g x * F x / w x) (hbF : b x = f x * F x / w x)
    (hW : f x * gp x - fp x * g x = w x) (hw : w x ≠ 0) (hx : K ≤ x) :
    HasDerivWithinAt
      (fun y => fp y * (∫ s in Ici y, a s) - gp y * (∫ s in Ici y, b s))
      (P x * (fp x * (∫ s in Ici x, a s) - gp x * (∫ s in Ici x, b s)) +
        Q x * (f x * (∫ s in Ici x, a s) - g x * (∫ s in Ici x, b s)) + F x)
      (Ici K) x := by
  apply (hasDerivWithinAt_responseJet
    (fpp := fun y => P y * fp y + Q y * f y)
    (gpp := fun y => P y * gp y + Q y * g y) hfp hgp ha hb hia hib hx).congr_deriv
  rw [haF, hbF]
  field_simp [hw]
  linear_combination F x * hW

end GiantVortex.ForwardTailGreen
