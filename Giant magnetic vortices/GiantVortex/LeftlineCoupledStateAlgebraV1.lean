module

public import GiantVortex.WeberActualModelKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact algebra and true within-ray jet assembly for the coupled source
state. Every input jet is the actual output of a scalar or Green producer;
no target coupled state or coupled derivative is assumed. -/

public section

open Set

namespace GiantVortex.LeftlineCoupledStateAlgebraV1

open WeberActualModelKernel

/-- The normalized scalar/Green identities and the literal affine fixed
point give the exact magnetic forcing identity. All normalizers are actual
nonzero values; no unknown raw scalar is divided out. -/
theorem coupled_forcing_identity {D h p η A B σ u S G d r : ℝ}
    (hD : D ≠ 0) (hp : p ≠ 0)
    (hh : h = d * D) (hS : S / D = η * A) (hG : G / p = B)
    (hu : u = 1 + B) (hfeedback : h * η * σ = r * p) :
    p + G = p * u ∧ h * η * (A + σ * u) = d * S + r * (p + G) := by
  have hSeq : S = η * A * D := (div_eq_iff hD).mp hS
  have hGeq : G = B * p := (div_eq_iff hp).mp hG
  have hψ : p + G = p * u := by rw [hGeq, hu]; ring
  have hScalar : h * η * A = d * S := by rw [hh, hSeq]; ring
  refine ⟨hψ, ?_⟩
  calc
    h * η * (A + σ * u) = h * η * A + (h * η * σ) * u := by ring
    _ = d * S + (r * p) * u := by rw [hScalar, hfeedback]
    _ = d * S + r * (p + G) := by rw [hψ]; ring

/-- The actual homogeneous D, base p, scalar response S and magnetic Green
response G produce all four true coupled first jets on the same closed ray.
The two forcing identities are explicit outputs of the preceding algebra. -/
theorem exists_coupled_state_of_actual_response_jets {a : ℝ}
    (D E S Sp p p1 G Gp V c d r h0 f g : C(Iic a, ℝ))
    (hD : ∀ x : Iic a, HasDerivWithinAt (clamp D) (E x) (Iic a) x.val)
    (hE : ∀ x : Iic a, HasDerivWithinAt (clamp E) (V x * D x) (Iic a) x.val)
    (hS : ∀ x : Iic a, HasDerivWithinAt (clamp S) (Sp x) (Iic a) x.val)
    (hSp : ∀ x : Iic a, HasDerivWithinAt (clamp Sp) (V x * S x + f x) (Iic a) x.val)
    (hp : ∀ x : Iic a, HasDerivWithinAt (clamp p) (p1 x) (Iic a) x.val)
    (hp1 : ∀ x : Iic a, HasDerivWithinAt (clamp p1) (h0 x) (Iic a) x.val)
    (hG : ∀ x : Iic a, HasDerivWithinAt (clamp G) (Gp x) (Iic a) x.val)
    (hGp : ∀ x : Iic a, HasDerivWithinAt (clamp Gp) (g x) (Iic a) x.val)
    (hf : ∀ x : Iic a, f x = c x * (p x + G x))
    (hh0 : ∀ x : Iic a, h0 x = d x * D x)
    (hg : ∀ x : Iic a, g x = d x * S x + r x * (p x + G x)) :
    ∃ ξ ξp ψ ψp : C(Iic a, ℝ),
      (∀ x : Iic a, ξ x = D x + S x ∧ ξp x = E x + Sp x ∧
        ψ x = p x + G x ∧ ψp x = p1 x + Gp x) ∧
      ∀ x : Iic a,
        HasDerivWithinAt (clamp ξ) (ξp x) (Iic a) x.val ∧
        HasDerivWithinAt (clamp ψ) (ψp x) (Iic a) x.val ∧
        HasDerivWithinAt (clamp ξp) (V x * ξ x + c x * ψ x) (Iic a) x.val ∧
        HasDerivWithinAt (clamp ψp) (d x * ξ x + r x * ψ x) (Iic a) x.val := by
  let ξ : C(Iic a, ℝ) := ⟨fun x => D x + S x, D.continuous.add S.continuous⟩
  let ξp : C(Iic a, ℝ) := ⟨fun x => E x + Sp x, E.continuous.add Sp.continuous⟩
  let ψ : C(Iic a, ℝ) := ⟨fun x => p x + G x, p.continuous.add G.continuous⟩
  let ψp : C(Iic a, ℝ) := ⟨fun x => p1 x + Gp x, p1.continuous.add Gp.continuous⟩
  refine ⟨ξ, ξp, ψ, ψp, fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · change HasDerivWithinAt (fun t => clamp D t + clamp S t) (E x + Sp x) (Iic a) x.val
    exact (hD x).fun_add (hS x)
  · change HasDerivWithinAt (fun t => clamp p t + clamp G t) (p1 x + Gp x) (Iic a) x.val
    exact (hp x).fun_add (hG x)
  · change HasDerivWithinAt (fun t => clamp E t + clamp Sp t)
      (V x * (D x + S x) + c x * (p x + G x)) (Iic a) x.val
    convert (hE x).fun_add (hSp x) using 1
    rw [hf x]
    ring
  · change HasDerivWithinAt (fun t => clamp p1 t + clamp Gp t)
      (d x * (D x + S x) + r x * (p x + G x)) (Iic a) x.val
    convert (hp1 x).fun_add (hGp x) using 1
    rw [hh0 x, hg x]
    ring

end GiantVortex.LeftlineCoupledStateAlgebraV1

end
