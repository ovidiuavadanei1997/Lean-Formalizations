module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Differentiating a square identity with genuine within derivatives. -/

public section
open Set
namespace GiantVortex.RadialFiniteWeber

theorem first_square_relation {s : Set ℝ} {x p₁ Γ₁ A₁ : ℝ}
    {p Γ A : ℝ → ℝ} (hx : x ∈ s) (hs : UniqueDiffWithinAt ℝ s x)
    (hp : HasDerivWithinAt p p₁ s x) (hΓ : HasDerivWithinAt Γ Γ₁ s x)
    (hA : HasDerivWithinAt A A₁ s x)
    (heq : ∀ y ∈ s, p y ^ 2 = Γ y ^ 2 - A y) :
    p x * p₁ = Γ x * Γ₁ - A₁ / 2 := by
  have h := (((hΓ.fun_pow 2).sub hA).congr_of_mem heq hx).derivWithin hs
  rw [(hp.fun_pow 2).derivWithin hs] at h
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  linarith only [h]

theorem second_square_relation {s : Set ℝ} {x p₁ p₂ Γ₁ Γ₂ A₂ : ℝ}
    {p dp Γ dΓ dA : ℝ → ℝ} (hx : x ∈ s) (hs : UniqueDiffWithinAt ℝ s x)
    (hp : HasDerivWithinAt p p₁ s x) (hdp : HasDerivWithinAt dp p₂ s x)
    (hΓ : HasDerivWithinAt Γ Γ₁ s x) (hdΓ : HasDerivWithinAt dΓ Γ₂ s x)
    (hA : HasDerivWithinAt dA A₂ s x) (hep : dp x = p₁) (heΓ : dΓ x = Γ₁)
    (heq : ∀ y ∈ s, p y * dp y = Γ y * dΓ y - dA y / 2) :
    p x * p₂ + p₁ ^ 2 = Γ₁ ^ 2 + Γ x * Γ₂ - A₂ / 2 := by
  have h := (((hΓ.fun_mul hdΓ).sub (hA.div_const 2)).congr_of_mem heq hx).derivWithin hs
  rw [(hp.fun_mul hdp).derivWithin hs, hep, heΓ] at h
  nlinarith only [h]

end GiantVortex.RadialFiniteWeber
end
