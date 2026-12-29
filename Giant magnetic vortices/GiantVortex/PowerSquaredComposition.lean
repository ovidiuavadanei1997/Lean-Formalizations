module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Derivative formulas for a power multiplied by a function of the squared radius. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.PowerSquaredComposition

@[expose] noncomputable def value (p : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  u ^ p * f (u ^ 2)

@[expose] noncomputable def firstJet (p : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  p * u ^ (p - 1) * f (u ^ 2) + u ^ p * (deriv f (u ^ 2) * (2 * u))

theorem hasDerivAt_value {p u : ℝ} {f : ℝ → ℝ}
    (hu : u ≠ 0) (hf : DifferentiableAt ℝ f (u ^ 2)) :
    HasDerivAt (value p f) (firstJet p f u) u := by
  have hs : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 u
  exact (Real.hasDerivAt_rpow_const (Or.inl hu)).mul
    (hf.hasDerivAt.comp u (h := fun v : ℝ => v ^ 2) hs)

theorem hasDerivAt_firstJet {p u : ℝ} {f : ℝ → ℝ}
    (hu : u ≠ 0) (hf : DifferentiableAt ℝ f (u ^ 2))
    (hf' : DifferentiableAt ℝ (deriv f) (u ^ 2)) :
    HasDerivAt (firstJet p f)
      ((p * ((p - 1) * u ^ (p - 1 - 1))) * f (u ^ 2) +
        p * u ^ (p - 1) * (deriv f (u ^ 2) * (2 * u)) +
        (p * u ^ (p - 1) * (deriv f (u ^ 2) * (2 * u)) +
          u ^ p * (deriv (deriv f) (u ^ 2) * (2 * u) * (2 * u) +
            deriv f (u ^ 2) * 2))) u := by
  have hs : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 u
  have hg := hf.hasDerivAt.comp u (h := fun v : ℝ => v ^ 2) hs
  have hg' := hf'.hasDerivAt.comp u (h := fun v : ℝ => v ^ 2) hs
  have ht : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul 2
  exact (((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hu)).const_mul p).mul hg).add
    ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hu)).mul
      (hg'.mul ht))

theorem deriv_value_eventuallyEq {p u : ℝ} {f : ℝ → ℝ}
    (hu : u ≠ 0) (hf : Differentiable ℝ f) :
    deriv (value p f) =ᶠ[𝓝 u] firstJet p f := by
  filter_upwards [eventually_ne_nhds hu] with v hv
  exact (hasDerivAt_value hv (hf (v ^ 2))).deriv

theorem second_deriv_value {p u : ℝ} {f : ℝ → ℝ}
    (hu : 0 < u) (hf : Differentiable ℝ f)
    (hf' : DifferentiableAt ℝ (deriv f) (u ^ 2)) :
    deriv (deriv (value p f)) u = u ^ (p - 2) *
      (p * (p - 1) * f (u ^ 2) + 2 * (2 * p + 1) * u ^ 2 * deriv f (u ^ 2) +
        4 * u ^ 4 * deriv (deriv f) (u ^ 2)) := by
  rw [(deriv_value_eventuallyEq hu.ne' hf).deriv_eq,
    (hasDerivAt_firstJet hu.ne' (hf (u ^ 2)) hf').deriv]
  rw [show p - 1 - 1 = p - 2 by ring, Real.rpow_sub hu p 2,
    Real.rpow_sub hu p 1, Real.rpow_two, Real.rpow_one]
  field_simp [hu.ne']
  ring

end GiantVortex.PowerSquaredComposition
end
