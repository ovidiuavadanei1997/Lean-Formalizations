module

public import GiantVortex.PrivateWeightedVolterra
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Product-state calculus for the literal position D*w and velocity
E*w+J/D. The analytic derivative facts are supplied by the proved Volterra
and primitive calculus when this algebraic lemma is applied. -/

public section

open Set

namespace GiantVortex.PrivateVolterraStateCalculus

open PrivateWeightedVolterra

@[expose] noncomputable def state {c : ℝ}
    (D E w J : C(Iic c, ℝ)) (hD : ∀ x, D x ≠ 0) : C(Iic c, ℝ × ℝ) :=
  ⟨(fun x => (D x * w x, E x * w x + J x / D x)),
    (D.continuous.mul w.continuous).prodMk
      ((E.continuous.mul w.continuous).add (J.continuous.div D.continuous hD))⟩

theorem state_solution {c ν : ℝ}
    (D E w J q : C(Iic c, ℝ)) (hD : ∀ x, D x ≠ 0)
    (hd : ∀ x : Iic c, HasDerivWithinAt (clampScalar D) (E x) (Iic c) (x : ℝ))
    (he : ∀ x : Iic c, HasDerivWithinAt (clampScalar E)
      (((x : ℝ) ^ 2 / 4 - ν / 2) * D x) (Iic c) (x : ℝ))
    (hw : ∀ x : Iic c, HasDerivWithinAt (clampScalar w)
      ((D x ^ 2)⁻¹ * J x) (Iic c) (x : ℝ))
    (hj : ∀ x : Iic c, HasDerivWithinAt (clampScalar J)
      (D x ^ 2 * q x * w x) (Iic c) (x : ℝ)) :
    ∀ x : Iic c,
      HasDerivWithinAt
        (fun t : ℝ => (state D E w J hD ⟨min t c, min_le_right t c⟩).1)
        (state D E w J hD x).2 (Iic c) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (state D E w J hD ⟨min t c, min_le_right t c⟩).2)
        ((((x : ℝ) ^ 2 / 4 - ν / 2) + q x) * (state D E w J hD x).1)
        (Iic c) (x : ℝ) := by
  intro x
  have happ (F : C(Iic c, ℝ)) : clampScalar F (x : ℝ) = F x := by
    simp only [clampScalar, min_eq_left x.property]
  have hclD : clampScalar D (x : ℝ) ≠ 0 := by rw [happ]; exact hD x
  constructor
  · change HasDerivWithinAt (fun t => clampScalar D t * clampScalar w t)
      (E x * w x + J x / D x) (Iic c) (x : ℝ)
    convert (hd x).mul (hw x) using 1
    simp only [happ]
    field_simp [hD x]
  · change HasDerivWithinAt
      (fun t => clampScalar E t * clampScalar w t + clampScalar J t / clampScalar D t)
      ((((x : ℝ) ^ 2 / 4 - ν / 2) + q x) * (D x * w x)) (Iic c) (x : ℝ)
    convert ((he x).mul (hw x)).add ((hj x).div (hd x) hclD) using 1
    simp only [happ]
    field_simp [hD x]
    ring

end GiantVortex.PrivateVolterraStateCalculus

end
