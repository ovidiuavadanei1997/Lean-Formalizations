module

public import GiantVortex.RadiusSquareRootMultiplier
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The full differentiated Langer conjugation on a window strictly below R. -/

public section
open Set
namespace GiantVortex.ScalarSquareRootConjugation

theorem hasDerivWithinAt_sqrt_mul {s : Set ℝ} {R x : ℝ} {f : ℝ → ℝ} {fp : ℝ}
    (hx : x < R) (hf : HasDerivWithinAt f fp s x) :
    HasDerivWithinAt (fun t => Real.sqrt (R-t)*f t)
      (Real.sqrt (R-x)*fp-f x/(2*Real.sqrt (R-x))) s x := by
  have hs := (((hasDerivAt_id x).const_sub R).sqrt (sub_pos.mpr hx).ne').hasDerivWithinAt (s := s)
  exact (hs.mul hf).congr_deriv (by dsimp; ring)

theorem hasDerivWithinAt_conjugate_velocity {s : Set ℝ} {R x V F : ℝ}
    {f fp : ℝ → ℝ} (hx : x < R)
    (hf : HasDerivWithinAt f (fp x) s x)
    (hfp : HasDerivWithinAt fp (fp x/(R-x)+V*f x+F) s x) :
    HasDerivWithinAt (fun t => Real.sqrt (R-t)*fp t-f t/(2*Real.sqrt (R-t)))
      ((V-1/(4*(R-x)^2))*(Real.sqrt (R-x)*f x)+Real.sqrt (R-x)*F) s x := by
  have hu := sub_pos.mpr hx
  have hs := (Real.sqrt_pos.mpr hu).ne'
  have hsq := Real.sq_sqrt hu.le
  have hd := (hasDerivWithinAt_sqrt_mul hx hfp).sub
    ((hf.mul (RadiusSquareRootMultiplier.inverse_sqrt_hasDerivAt hx).hasDerivWithinAt).div_const 2)
  convert hd using 1
  · funext t
    dsimp
    ring
  · generalize hq : Real.sqrt (R-x) = q at hs hsq ⊢
    rw [← hsq]
    field_simp [hs]
    ring

theorem hasDerivWithinAt_inv_sqrt_mul {s : Set ℝ} {R x : ℝ} {y : ℝ → ℝ} {yp : ℝ}
    (hx : x < R) (hy : HasDerivWithinAt y yp s x) :
    HasDerivWithinAt (fun t => y t/Real.sqrt (R-t))
      (yp/Real.sqrt (R-x)+y x/(2*(R-x)*Real.sqrt (R-x))) s x := by
  have hd := hy.mul (RadiusSquareRootMultiplier.inverse_sqrt_hasDerivAt hx).hasDerivWithinAt
  convert hd using 1
  · funext t
    dsimp
    ring
  · simp only [div_eq_mul_inv, mul_inv_rev]

theorem hasDerivWithinAt_inverse_conjugate_velocity {s : Set ℝ} {R x V F : ℝ}
    {y yp : ℝ → ℝ} (hx : x < R)
    (hy : HasDerivWithinAt y (yp x) s x)
    (hyp : HasDerivWithinAt yp ((V-1/(4*(R-x)^2))*y x+Real.sqrt (R-x)*F) s x) :
    HasDerivWithinAt (fun t => yp t/Real.sqrt (R-t)+y t/(2*(R-t)*Real.sqrt (R-t)))
      ((yp x/Real.sqrt (R-x)+y x/(2*(R-x)*Real.sqrt (R-x)))/(R-x)+
        V*(y x/Real.sqrt (R-x))+F) s x := by
  have hu := sub_pos.mpr hx
  have hs := (Real.sqrt_pos.mpr hu).ne'
  have hsq := Real.sq_sqrt hu.le
  have hd := (hasDerivWithinAt_inv_sqrt_mul hx hyp).add
    (((hasDerivWithinAt_inv_sqrt_mul hx hy).div
      (((hasDerivAt_id x).const_sub R).hasDerivWithinAt) hu.ne').div_const 2)
  convert hd using 1
  · funext t
    dsimp
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · dsimp
    generalize hq : Real.sqrt (R-x) = q at hs hsq ⊢
    rw [← hsq]
    field_simp [hs]
    ring

end GiantVortex.ScalarSquareRootConjugation
end
