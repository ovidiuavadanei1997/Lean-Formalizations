module

public import GiantVortex.ModifiedBesselModeDerivatives
public import GiantVortex.ModifiedBesselKEquations
public import GiantVortex.ModifiedBesselIEquations
public import GiantVortex.ModifiedBesselIBounds
public import GiantVortex.Frozen.ExteriorMagneticDecayV1
public import GiantVortex.Frozen.ExteriorMagneticGrowthV1
public import GiantVortex.Frozen.ExteriorScalarDecayV1
public import GiantVortex.Frozen.ExteriorScalarGrowthV1
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual first and second derivatives of the literal scaled radial modes.
The real representatives are local integral expressions, never fallback
extensions of the positive-carrier K definition. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ModifiedBessel

private theorem hasDerivAt_deriv_scaled {f : ℝ → ℝ} {q u v : ℝ}
    (hq : 0 < q) (hu : 0 < u)
    (hf : ∀ x, 0 < x → DifferentiableAt ℝ f x)
    (hdf : HasDerivAt (deriv f) v (q * u)) :
    HasDerivAt (deriv (fun z => f (q * z))) (v * q ^ 2) u := by
  have heq : deriv (fun z => f (q * z)) =ᶠ[𝓝 u]
      (fun z => deriv f (q * z) * q) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    simpa only [mul_one, Function.comp_def] using
      ((hf (q * x) (mul_pos hq hx)).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul q)).deriv
  refine (((hdf.comp u ((hasDerivAt_id u).const_mul q)).mul_const q).congr_deriv ?_).congr_of_eventuallyEq heq
  simp only [mul_one]
  ring

/-- Actual second derivative of the scaled order-zero decaying representative. -/
theorem hasDerivAt_deriv_scaled_k0 (q u : Ioi (0 : ℝ)) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.exp (-((q : ℝ) * z) * Real.cosh t)
    HasDerivAt (deriv f)
      ((-1 / (u : ℝ)) * deriv f u + (q : ℝ) ^ 2 * f u) (u : ℝ) := by
  dsimp only
  have h := hasDerivAt_deriv_scaled q.property u.property
    (fun x hx => (hasDerivAt_integral_K_zero ⟨x, hx⟩).differentiableAt)
    (hasDerivAt_deriv_integral_K_zero
      ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩)
  refine h.congr_deriv ?_
  rw [(hasDerivAt_integral_k0 q u).deriv, ← k0_eq_integral q u]
  simp only [k0, k1]
  field_simp [q.property.ne', u.property.ne']
  ring

/-- Actual second derivative of the scaled order-zero growing mode. -/
theorem hasDerivAt_deriv_scaled_i0 (q u : Ioi (0 : ℝ)) :
    let f : ℝ → ℝ := fun z => I 0 ((q : ℝ) * z)
    HasDerivAt (deriv f)
      ((-1 / (u : ℝ)) * deriv f u + (q : ℝ) ^ 2 * f u) (u : ℝ) := by
  dsimp only
  have h := hasDerivAt_deriv_scaled q.property u.property
    (fun x _ => (hasDerivAt_I_zero x).differentiableAt)
    (hasDerivAt_deriv_I_zero (mul_pos q.property u.property))
  refine h.congr_deriv ?_
  rw [(hasDerivAt_i0 q u).deriv]
  simp only [i1]
  field_simp [q.property.ne', u.property.ne']
  ring

/-- The radial prefactor reverses the sign of the first-derivative coefficient. -/
theorem hasDerivAt_deriv_scaled_k1 (q u : Ioi (0 : ℝ)) :
    let f : ℝ → ℝ := fun z => z * ∫ t in Ioi (0 : ℝ),
      Real.cosh t * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    HasDerivAt (deriv f)
      ((1 / (u : ℝ)) * deriv f u + (q : ℝ) ^ 2 * f u) (u : ℝ) := by
  dsimp only
  have heq :
      deriv (fun z : ℝ => z * ∫ t in Ioi (0 : ℝ),
        Real.cosh t * Real.exp (-((q : ℝ) * z) * Real.cosh t)) =ᶠ[𝓝 (u : ℝ)]
      (fun z => -(q : ℝ) * z * ∫ t in Ioi (0 : ℝ),
        Real.exp (-((q : ℝ) * z) * Real.cosh t)) := by
    filter_upwards [Ioi_mem_nhds u.property] with x hx
    simpa only [k0_eq_integral] using (hasDerivAt_integral_k1 q ⟨x, hx⟩).deriv
  have h := ((hasDerivAt_id (u : ℝ)).const_mul (-(q : ℝ))).mul
    (hasDerivAt_integral_k0 q u)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq heq
  rw [(hasDerivAt_integral_k1 q u).deriv, ← k1_eq_mul_integral q u]
  simp only [id_eq, mul_one, ← k0_eq_integral q u]
  field_simp [u.property.ne']

/-- Actual second derivative of the growing magnetic mode, including its prefactor. -/
theorem hasDerivAt_deriv_scaled_i1 (q u : Ioi (0 : ℝ)) :
    let f : ℝ → ℝ := fun z => z * I 1 ((q : ℝ) * z)
    HasDerivAt (deriv f)
      ((1 / (u : ℝ)) * deriv f u + (q : ℝ) ^ 2 * f u) (u : ℝ) := by
  dsimp only
  have heq : deriv (fun z : ℝ => z * I 1 ((q : ℝ) * z)) =ᶠ[𝓝 (u : ℝ)]
      (fun z => (q : ℝ) * z * I 0 ((q : ℝ) * z)) := by
    filter_upwards [Ioi_mem_nhds u.property] with x hx
    simpa only [i0] using (hasDerivAt_i1 q ⟨x, hx⟩).deriv
  have h := ((hasDerivAt_id (u : ℝ)).const_mul (q : ℝ)).mul (hasDerivAt_i0 q u)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq heq
  rw [(hasDerivAt_i1 q u).deriv]
  simp only [id_eq, mul_one, i0, i1]
  field_simp [u.property.ne']

/-- Actual first derivative after removing the magnetic radial prefactor. -/
theorem hasDerivAt_normalized_k1 (q u : Ioi (0 : ℝ)) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    HasDerivAt f (-((q : ℝ) * k0 q u + f u / (u : ℝ))) (u : ℝ) := by
  dsimp only
  have h := (hasDerivAt_integral_K_one
    ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩).comp (u : ℝ)
      ((hasDerivAt_id (u : ℝ)).const_mul (q : ℝ))
  refine h.congr_deriv ?_
  rw [← K_one_eq_integral ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩]
  simp only [mul_one, k0]
  field_simp [q.property.ne', u.property.ne']

/-- Actual first derivative of the normalized growing order-one mode. -/
theorem hasDerivAt_normalized_i1 (q u : Ioi (0 : ℝ)) :
    let f : ℝ → ℝ := fun z => I 1 ((q : ℝ) * z)
    HasDerivAt f ((q : ℝ) * i0 q u - f u / (u : ℝ)) (u : ℝ) := by
  dsimp only
  have h := (hasDerivAt_I_one_pos (mul_pos q.property u.property)).comp (u : ℝ)
    ((hasDerivAt_id (u : ℝ)).const_mul (q : ℝ))
  refine h.congr_deriv ?_
  simp only [mul_one, i0]
  field_simp [q.property.ne', u.property.ne']

/-- The normalized magnetic decaying mode has potential q² + 1/u². -/
theorem hasDerivAt_deriv_normalized_k1 (q u : Ioi (0 : ℝ)) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    HasDerivAt (deriv f)
      ((-1 / (u : ℝ)) * deriv f u +
        ((q : ℝ) ^ 2 + 1 / (u : ℝ) ^ 2) * f u) (u : ℝ) := by
  dsimp only
  have h := hasDerivAt_deriv_scaled q.property u.property
    (fun x hx => (hasDerivAt_integral_K_one ⟨x, hx⟩).differentiableAt)
    (hasDerivAt_deriv_integral_K_one
      ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩)
  refine h.congr_deriv ?_
  rw [(hasDerivAt_normalized_k1 q u).deriv]
  simp only [← K_one_eq_integral
    ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩, k0]
  field_simp [q.property.ne', u.property.ne']
  ring

/-- The normalized growing magnetic mode satisfies the same order-one equation. -/
theorem hasDerivAt_deriv_normalized_i1 (q u : Ioi (0 : ℝ)) :
    let f : ℝ → ℝ := fun z => I 1 ((q : ℝ) * z)
    HasDerivAt (deriv f)
      ((-1 / (u : ℝ)) * deriv f u +
        ((q : ℝ) ^ 2 + 1 / (u : ℝ) ^ 2) * f u) (u : ℝ) := by
  dsimp only
  have h := hasDerivAt_deriv_scaled q.property u.property
    (fun x _ => (hasDerivAt_I_one x).differentiableAt)
    (hasDerivAt_deriv_I_one (mul_pos q.property u.property))
  refine h.congr_deriv ?_
  rw [(hasDerivAt_normalized_i1 q u).deriv]
  simp only [i0]
  field_simp [q.property.ne', u.property.ne']
  ring

/-- Strict positivity is pointwise on the positive ray, for both growing raw modes
and their actual first derivatives. -/
theorem growing_modes_pos (q u : Ioi (0 : ℝ)) :
    0 < i1 q u ∧
    0 < deriv (fun z : ℝ => z * I 1 ((q : ℝ) * z)) (u : ℝ) ∧
    0 < i0 q u ∧
    0 < deriv (fun z : ℝ => I 0 ((q : ℝ) * z)) (u : ℝ) := by
  have h0 : 0 < i0 q u := I_zero_pos _
  have h1 : 0 < i1 q u :=
    mul_pos u.property (I_one_pos (mul_pos q.property u.property))
  refine ⟨h1, ?_, h0, ?_⟩
  · rw [(hasDerivAt_i1 q u).deriv]
    exact mul_pos (mul_pos q.property u.property) h0
  · rw [(hasDerivAt_i0 q u).deriv]
    exact mul_pos (div_pos q.property u.property) h1

/-- Removing the radial prefactor gives exactly the normalized decaying field. -/
theorem normalized_k1_value (q u : Ioi (0 : ℝ)) :
    (∫ t in Ioi (0 : ℝ),
      Real.cosh t * Real.exp (-((q : ℝ) * (u : ℝ)) * Real.cosh t)) =
      k1 q u / (u : ℝ) := by
  rw [k1_eq_mul_integral, mul_div_cancel_left₀ _ u.property.ne']

/-- The normalized growing field is the raw magnetic mode divided by radius. -/
theorem normalized_i1_value (q u : Ioi (0 : ℝ)) :
    I 1 ((q : ℝ) * (u : ℝ)) = i1 q u / (u : ℝ) := by
  simp only [i1]
  field_simp [u.property.ne']

/-- The public magnetic decay mode has the literal real representative used above. -/
theorem exteriorMagneticDecay_eq_literal (u : Ioi (0 : ℝ)) :
    exteriorMagneticDecay u = (u : ℝ) * ∫ t in Ioi (0 : ℝ),
      Real.cosh t * Real.exp (-((exteriorMagneticRate : ℝ) * (u : ℝ)) * Real.cosh t) :=
  k1_eq_mul_integral exteriorMagneticRate u

/-- The public magnetic growth mode is the literal compact-integral I mode. -/
theorem exteriorMagneticGrowth_eq_literal (u : Ioi (0 : ℝ)) :
    exteriorMagneticGrowth u = (u : ℝ) * I 1 ((exteriorMagneticRate : ℝ) * (u : ℝ)) := rfl

/-- The public scalar decay mode has exactly the order-zero real representative. -/
theorem exteriorScalarDecay_eq_literal (β : Ioo (0 : ℝ) 4) (u : Ioi (0 : ℝ)) :
    exteriorScalarDecay β u = ∫ t in Ioi (0 : ℝ),
      Real.exp (-((exteriorScalarRate β : ℝ) * (u : ℝ)) * Real.cosh t) :=
  k0_eq_integral (exteriorScalarRate β) u

/-- The public scalar growth mode is the literal compact-integral I mode. -/
theorem exteriorScalarGrowth_eq_literal (β : Ioo (0 : ℝ) 4) (u : Ioi (0 : ℝ)) :
    exteriorScalarGrowth β u = I 0 ((exteriorScalarRate β : ℝ) * (u : ℝ)) := rfl

/-- The four raw real representatives satisfy the homogeneous radial equations. -/
theorem scaled_radial_equations (q u : Ioi (0 : ℝ)) :
    let f₁ : ℝ → ℝ := fun z => z * ∫ t in Ioi (0 : ℝ),
      Real.cosh t * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    let g₁ : ℝ → ℝ := fun z => z * I 1 ((q : ℝ) * z)
    let f₀ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.exp (-((q : ℝ) * z) * Real.cosh t)
    let g₀ : ℝ → ℝ := fun z => I 0 ((q : ℝ) * z)
    (deriv (deriv f₁) u - deriv f₁ u / (u : ℝ) - (q : ℝ) ^ 2 * f₁ u = 0) ∧
    (deriv (deriv g₁) u - deriv g₁ u / (u : ℝ) - (q : ℝ) ^ 2 * g₁ u = 0) ∧
    (deriv (deriv f₀) u + deriv f₀ u / (u : ℝ) - (q : ℝ) ^ 2 * f₀ u = 0) ∧
    (deriv (deriv g₀) u + deriv g₀ u / (u : ℝ) - (q : ℝ) ^ 2 * g₀ u = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_deriv_scaled_k1 q u).deriv]
    ring
  · rw [(hasDerivAt_deriv_scaled_i1 q u).deriv]
    ring
  · rw [(hasDerivAt_deriv_scaled_k0 q u).deriv]
    ring
  · rw [(hasDerivAt_deriv_scaled_i0 q u).deriv]
    ring

/-- The order-one normalized representatives share the magnetic Gamma equation. -/
theorem normalized_radial_equations (q u : Ioi (0 : ℝ)) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    let g : ℝ → ℝ := fun z => I 1 ((q : ℝ) * z)
    (deriv (deriv f) u + deriv f u / (u : ℝ) -
      ((q : ℝ) ^ 2 + 1 / (u : ℝ) ^ 2) * f u = 0) ∧
    (deriv (deriv g) u + deriv g u / (u : ℝ) -
      ((q : ℝ) ^ 2 + 1 / (u : ℝ) ^ 2) * g u = 0) := by
  dsimp only
  constructor
  · rw [(hasDerivAt_deriv_normalized_k1 q u).deriv]
    ring
  · rw [(hasDerivAt_deriv_normalized_i1 q u).deriv]
    ring

/-- The order-zero Wronskian is 1/u for the actual real representatives. -/
theorem normalized_wronskian_zero (q u : Ioi (0 : ℝ)) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.exp (-((q : ℝ) * z) * Real.cosh t)
    let g : ℝ → ℝ := fun z => I 0 ((q : ℝ) * z)
    f u * deriv g u - deriv f u * g u = 1 / (u : ℝ) := by
  dsimp only
  simpa only [k0_eq_integral, i0] using radial_wronskian_zero q u

/-- Removing both magnetic prefactors gives the same positive Wronskian 1/u. -/
theorem normalized_wronskian_one (q u : Ioi (0 : ℝ)) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    let g : ℝ → ℝ := fun z => I 1 ((q : ℝ) * z)
    f u * deriv g u - deriv f u * g u = 1 / (u : ℝ) := by
  dsimp only
  rw [(hasDerivAt_normalized_i1 q u).deriv, (hasDerivAt_normalized_k1 q u).deriv]
  simp only [← K_one_eq_integral
    ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩, k0, i0]
  apply (eq_div_iff u.property.ne').mpr
  calc
    _ = ((q : ℝ) * (u : ℝ)) *
        (K 0 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ *
          I 1 ((q : ℝ) * (u : ℝ)) +
         K 1 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ *
          I 0 ((q : ℝ) * (u : ℝ))) := by ring
    _ = 1 := mul_K_I_wronskian_eq_one
      ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩

end GiantVortex.ModifiedBessel
end
