module

public import GiantVortex.ModifiedBesselModes
public import GiantVortex.ModifiedBesselWronskian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Derivatives and radial Wronskians of the literal positive-rate Bessel modes.
The K formulas use local real integral representatives at positive points. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

theorem k0_eq_integral (q u : Ioi (0 : ℝ)) :
    k0 q u = ∫ t in Ioi (0 : ℝ), Real.exp (-((q : ℝ) * (u : ℝ)) * Real.cosh t) := by
  exact K_zero_eq_integral ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩

theorem k1_eq_mul_integral (q u : Ioi (0 : ℝ)) :
    k1 q u = (u : ℝ) * ∫ t in Ioi (0 : ℝ),
      Real.cosh t * Real.exp (-((q : ℝ) * (u : ℝ)) * Real.cosh t) := by
  rw [k1, K_one_eq_integral]

theorem hasDerivAt_integral_k0 (q u : Ioi (0 : ℝ)) :
    HasDerivAt (fun z : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.exp (-((q : ℝ) * z) * Real.cosh t))
      (-((q : ℝ) / (u : ℝ)) * k1 q u) (u : ℝ) := by
  have h := (hasDerivAt_integral_K_zero
    ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩).comp (u : ℝ)
      ((hasDerivAt_id (u : ℝ)).const_mul (q : ℝ))
  convert h using 1
  · rfl
  · simp only [k1, mul_one]
    field_simp [u.property.ne']

theorem hasDerivAt_i0 (q u : Ioi (0 : ℝ)) :
    HasDerivAt (fun z : ℝ => I 0 ((q : ℝ) * z))
      (((q : ℝ) / (u : ℝ)) * i1 q u) (u : ℝ) := by
  convert (hasDerivAt_I_zero ((q : ℝ) * (u : ℝ))).comp (u : ℝ)
    ((hasDerivAt_id (u : ℝ)).const_mul (q : ℝ)) using 1
  · rfl
  · simp only [i1, mul_one]
    field_simp [u.property.ne']

theorem hasDerivAt_integral_k1 (q u : Ioi (0 : ℝ)) :
    HasDerivAt (fun z : ℝ => z * ∫ t in Ioi (0 : ℝ),
      Real.cosh t * Real.exp (-((q : ℝ) * z) * Real.cosh t))
      (-(q : ℝ) * (u : ℝ) * k0 q u) (u : ℝ) := by
  have h := (hasDerivAt_id (u : ℝ)).mul
    ((hasDerivAt_integral_K_one
      ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩).comp (u : ℝ)
      ((hasDerivAt_id (u : ℝ)).const_mul (q : ℝ)))
  convert h using 1
  · rfl
  · simp only [one_mul, mul_one]
    change -(q : ℝ) * (u : ℝ) * k0 q u =
      (∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-((q : ℝ) * (u : ℝ)) * Real.cosh t)) +
      (u : ℝ) * (-(K 0 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ +
        K 1 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ / ((q : ℝ) * (u : ℝ))) *
        (q : ℝ))
    rw [← K_one_eq_integral ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩]
    change -(q : ℝ) * (u : ℝ) * K 0 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ = _
    field_simp [q.property.ne', u.property.ne']
    ring

theorem hasDerivAt_i1 (q u : Ioi (0 : ℝ)) :
    HasDerivAt (fun z : ℝ => z * I 1 ((q : ℝ) * z))
      ((q : ℝ) * (u : ℝ) * i0 q u) (u : ℝ) := by
  have h := ((hasDerivAt_mul_I_one ((q : ℝ) * (u : ℝ))).comp (u : ℝ)
    ((hasDerivAt_id (u : ℝ)).const_mul (q : ℝ))).const_mul (1 / (q : ℝ))
  convert h using 1
  · funext z
    change z * I 1 ((q : ℝ) * z) =
      (1 / (q : ℝ)) * (((q : ℝ) * z) * I 1 ((q : ℝ) * z))
    field_simp [q.property.ne']
  · simp only [i0, mul_one]
    field_simp [q.property.ne']

theorem radial_wronskian_zero (q u : Ioi (0 : ℝ)) :
    k0 q u * deriv (fun z : ℝ => I 0 ((q : ℝ) * z)) (u : ℝ) -
      deriv (fun z : ℝ => ∫ t in Ioi (0 : ℝ),
        Real.exp (-((q : ℝ) * z) * Real.cosh t)) (u : ℝ) * i0 q u = 1 / (u : ℝ) := by
  rw [(hasDerivAt_i0 q u).deriv, (hasDerivAt_integral_k0 q u).deriv]
  apply (eq_div_iff u.property.ne').mpr
  calc
    (k0 q u * ((↑q / ↑u) * i1 q u) - (-(↑q / ↑u) * k1 q u) * i0 q u) * (u : ℝ) =
      ((q : ℝ) * (u : ℝ)) *
        (K 0 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ * I 1 ((q : ℝ) * (u : ℝ)) +
         K 1 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ * I 0 ((q : ℝ) * (u : ℝ))) := by
      simp only [k0, k1, i0, i1]
      field_simp [u.property.ne']
      ring
    _ = 1 := mul_K_I_wronskian_eq_one ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩

theorem radial_wronskian_one (q u : Ioi (0 : ℝ)) :
    k1 q u * deriv (fun z : ℝ => z * I 1 ((q : ℝ) * z)) (u : ℝ) -
      deriv (fun z : ℝ => z * ∫ t in Ioi (0 : ℝ),
        Real.cosh t * Real.exp (-((q : ℝ) * z) * Real.cosh t)) (u : ℝ) * i1 q u = (u : ℝ) := by
  rw [(hasDerivAt_i1 q u).deriv, (hasDerivAt_integral_k1 q u).deriv]
  calc
    k1 q u * ((q : ℝ) * (u : ℝ) * i0 q u) -
        (-(q : ℝ) * (u : ℝ) * k0 q u) * i1 q u =
      (u : ℝ) * (((q : ℝ) * (u : ℝ)) *
        (K 0 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ * I 1 ((q : ℝ) * (u : ℝ)) +
         K 1 ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ * I 0 ((q : ℝ) * (u : ℝ)))) := by
      simp only [k0, k1, i0, i1]
      ring
    _ = (u : ℝ) := by
      simpa only [mul_one] using congrArg (fun z : ℝ => (u : ℝ) * z)
        (mul_K_I_wronskian_eq_one ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩)

end GiantVortex.ModifiedBessel
end
